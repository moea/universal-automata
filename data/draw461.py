"""Draw the compact Rule 461 tiles from their finite trajectories.

Python 3.10+, pdflatex with Latin Modern, no Python dependencies.
Run python3 -B data/draw461.py -o rule461.pdf to obtain the standalone
figure. The computation uses the same cell sets and update rule as the
Lean data generator. All plotted squares are exact unit lattice cells.
"""
import argparse
from pathlib import Path
import shutil
import subprocess
import tempfile

from rule461 import H, step

if not __debug__:
    raise RuntimeError('Run with assertions enabled')

# Coordinates increase east and south. Tick zero is the instant the two
# input anchors reach the edges, 32 ticks after the initial block picture.
# At tick 324 both inputs reach the veto in the compact gate.

M, G, VETO = 88, 868, 324
INK, STATIC, BORDER = (40,50,66), (70,84,104), (150,160,175)
A, B, OUT = (0,110,200), (200,60,30), (110,70,170)
PALE = {A: (80,155,216), B: (229,136,105), OUT: (185,168,220)}
WIDTH, HEIGHT, SIZE = 448, 229, 184


def read(file):
    words = iter(map(int, file.read_text().split()))
    assert (next(words), next(words)) == (M, G)

    def cells():
        n = next(words)
        p = {(next(words), next(words)) for _ in range(n)}
        assert len(p) == n
        return p

    gate, bypass = cells(), cells()
    assert not list(words)
    return bypass, gate


def move(shape, x, y):
    return {(i+x, j+y) for i, j in shape}


def histories(rest, gate):
    """One horizontal-only and one vertical-only input with the idle run removed."""
    idle = [rest]
    for t in range(4):
        idle.append(step(idle[-1], t))
    assert idle[-1] == rest
    west = {(-M-16+y, 16-x) for x, y in H}
    north = {(-16+y, -M-16+x) for x, y in H}
    traces = {}
    for a, b in [(True,False), (False,True), (True,True)]:
        z = rest | (west if a else set()) | (north if b else set())
        trail = []
        for t in range(-32, G+33):
            delta = z ^ idle[t % 4]
            if gate and t == VETO+48:
                mid = {(2+y, 6-x) for x, y in H}
                assert delta == (mid if a and not b else set())
            if t in (G-32, G, G+32):
                k = (t-G)//2
                east = {(M+k+x, -k-y) for x, y in H}
                south = move(H, k, M+k)
                if gate:
                    expected = (east | south) if a and not b else set()
                else:
                    expected = south if b else set()
                assert delta == expected
            if a != b:
                trail.append((t, delta))
            z = step(z, t)
        if a != b:
            traces[A if a else B] = trail
    return traces


# Arrowheads mark translations between t and t+2. Where a fork produces
# two particles we specify the required direction as well as the time.
STEPS = (
    {A: [(48,1,-1)],
     B: [(34,1,1), (148,1,1), (244,-1,1), (328,-1,-1), (404,1,-1),
         (462,1,1), (628,-1,-1), (806,1,1)]},
    {A: [(38,1,-1), (180,-1,1), (320,1,-1), (538,1,-1),
         (590,-1,-1), (686,-1,1), (674,1,1), (810,1,1), (832,1,-1)],
     B: [(104,-1,-1), (198,1,1)]}
)


def midpoint(z, after, dx, dy):
    hits = []
    for n in (5, 3):
        arms = {(i,i+1) for i in range(n)} | {(i+1,i) for i in range(n)}
        for end in ((n+1,n), (n,n+1)):
            orient = {(dx*x, dy*y) for x,y in arms | {end}}
            for x,y in z:
                shape = move(orient, x, y-dy)
                if shape <= z and move(shape, dx, dy) <= after:
                    hits.append((x+dx*n/2+.5, y-dy+dy*n/2+.5))
        if hits:
            break
    assert len(hits) == 1, hits
    return hits[0]


def color(c):
    return ' '.join(f'{i/255:.5f}' for i in c)


def page(data):
    graphics, text = [], []
    g = graphics.append

    def label(x, y, s, ink=INK, size=11, anchor=''):
        text.append(r'\put(%.3f,%.3f){\makebox(0,0)[%s]{\color[RGB]{%s}\fontsize{%sbp}{%sbp}\selectfont %s}}'
                    % (x, HEIGHT-y, anchor, ','.join(map(str,ink)), size, size, s))

    def arrow(x, y, dx, dy, ink):
        g(f'q {color(ink)} RG {color(ink)} rg {dx} {dy} {-dy} {dx} {x} {y} cm '
          '1.20 w -10 0 m -3 0 l S 0 0 m -4 2.3 l -4 -2.3 l h f Q')

    g(f'q 1 0 0 -1 0 {HEIGHT} cm 1 1 1 rg 0 0 {WIDTH} {HEIGHT} re f')
    for kind, rest in enumerate(data):
        x, y = (20,244)[kind], 24
        mid = SIZE/2
        traces = histories(rest, kind)
        layers = {A:set(), B:set(), OUT:set()}
        for c, trail in traces.items():
            for t, points in trail:
                key = OUT if kind and c == A and t >= VETO+48 else c
                layers[key].update(points)

        g(f'q {SIZE/176:.7f} 0 0 {SIZE/176:.7f} {x} {y} cm 0 0 176 176 re W n')
        # Draw both colors in a cell visited by two paths. The resting
        # apparatus takes precedence at sites that also see a moving signal.
        assert not (layers[A] & layers[B] & layers[OUT])
        drawn = set()
        for col, cells in [(PALE[k], v-rest) for k, v in layers.items()] + [(STATIC, rest)]:
            g(f'{color(col)} rg')
            for i, j in sorted(cells):
                if -M <= i < M and -M <= j < M:
                    if (i,j) in drawn:
                        g(f'{i+M} {j+M} m {i+M+1} {j+M} l {i+M+1} {j+M+1} l h')
                    else:
                        g(f'{i+M} {j+M} 1 1 re')
                    drawn.add((i,j))
            g('f')
        for key, steps in STEPS[kind].items():
            trail = dict(traces[key])
            for t, u, v in steps:
                a, b = midpoint(trail[t], trail[t+2], u, v)
                ink = OUT if kind and key == A and t >= VETO+48 else key
                g(f'q {color(ink)} rg 1 1 1 RG 0.45 w 1 j '
                  f'{u} {v} {-v} {u} {a+M} {b+M} cm '
                  '2.35 0 m -1.85 -2.42 l -1.05 0 l -1.85 2.42 l h B Q')
        g('Q')
        g(f'{color(BORDER)} RG 0.48 w {x} {y} {SIZE} {SIZE} re S')
        label(x, y-12, ('pass','gate')[kind], size=11, anchor='l')
        label(x-9, y+mid-10, 'a', A)
        arrow(x-2, y+mid, 1, 0, A)
        label(x+mid-9, y-9, 'b', B)
        arrow(x+mid, y-2, 0, 1, B)
        side = OUT if kind else BORDER
        label(x+SIZE+9, y+mid-10, 'g' if kind else '0', OUT if kind else STATIC)
        arrow(x+SIZE+12, y+mid, 1, 0, side)
        side = OUT if kind else B
        label(x+mid-9, y+SIZE+9, 'g' if kind else 'b', side)
        arrow(x+mid, y+SIZE+12, 0, 1, side)
    g('Q')
    return r'''\documentclass{article}
\usepackage[T1]{fontenc}
\usepackage{lmodern,xcolor}
\pdfinfoomitdate=1
\pdftrailerid{}
\pdfsuppressptexinfo=15
\begin{document}
\pdfhorigin=0bp\pdfvorigin=0bp
\pdfpagewidth=%sbp\pdfpageheight=%sbp
\unitlength=1bp
\sffamily
\shipout\hbox{\pdfliteral page{%s}\begin{picture}(%s,%s)
%s
\end{picture}}
\end{document}
''' % (WIDTH, HEIGHT, '\n'.join(graphics), WIDTH, HEIGHT, '\n'.join(text))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--data', type=Path, default=Path(__file__).parent / 'tiles' / '461.txt')
    ap.add_argument('-o', '--output', type=Path, default=Path('rule461.pdf'))
    args = ap.parse_args()
    tex = shutil.which('pdflatex') or next((Path.home()/'texlive').glob('*/bin/*/pdflatex'), None)
    if not tex:
        raise SystemExit('Install pdfLaTeX and Latin Modern to generate the figure.')
    with tempfile.TemporaryDirectory() as tmp:
        p = Path(tmp) / 'rule461.tex'
        p.write_text(page(read(args.data)))
        cmd = [str(tex), '-interaction=nonstopmode', '-halt-on-error', p.name]
        result = subprocess.run(cmd, cwd=tmp, capture_output=True, text=True)
        if result.returncode:
            raise SystemExit(result.stdout)
        shutil.copyfile(p.with_suffix('.pdf'), args.output)


if __name__ == '__main__':
    main()
