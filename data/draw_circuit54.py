"""Draw the Rule 54 circuit of rule 1696 and its gates from towers.json.

Two TikZ pictures are written to papers/census/figures: the module with its
signals (fig-circuit1696.tex) and the gates in action (fig-gates.tex), which
also shows an XOR junction of rule 3088. Every cell drawn is read from the
initial pictures of lean/Rule54/Circuits/towers.json or from their simulation.
Before drawing, the program evolves three modules on a cylinder for all eight
input triples and checks that

- each labelled wire carries the stated signal in the stated direction,
- the marked gates are all the copies of four pictures, one of a split, two of
  a veto and one of a merge, and all other live cells but those at two bends
  lie on wires, where a live cell has two live neighbours,
- a vetoing signal arrives before the signal that it stops,
- the gates work for the reasons given in the article,
- layers zero and one show two generations of Rule 54.

  python3 -B data/draw_circuit54.py [--check]

With --check the files are compared and not written. Python 3.10+, no
dependencies. Rules are numbered as in the papers.
"""
import argparse
from pathlib import Path
import sys

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "papers"), str(ROOT / "lean/Rule54/Circuits"), str(ROOT / "data")]
from check_circuit_occurrence import update  # noqa: E402
from generate import circuits  # noqa: E402
from wolfram import to_lean  # noqa: E402

FIGURES = ROOT / "papers/census/figures"
CIRCUITS = {c["rule"]: c for c in circuits()}
TRIPLES = [(r, m, l) for l in (0, 1) for m in (0, 1) for r in (0, 1)]

# The signals of Section 4.2 of the article as functions of (rho, mu, lambda).
SIGNALS = {
    r"\rho": lambda r, m, l: r,
    r"\mu": lambda r, m, l: m,
    r"\partial_j": lambda r, m, l: r ^ m,
    r"\partial_{j+1}": lambda r, m, l: m ^ l,
    r"\varsigma_1": lambda r, m, l: r & ~m & 1,
    r"\varsigma_2": lambda r, m, l: r & m,
    r"\varsigma_3": lambda r, m, l: r | m,
    r"\varsigma_4": lambda r, m, l: (m ^ l) & ~(r & ~m) & 1,
    r"\varsigma_5": lambda r, m, l: (r & ~m & 1) | (m ^ l),
    r"\mu^+": lambda r, m, l: m ^ (r | l),
}
# Labelled wire cells: (x, y), direction of travel, signal, side of the label.
# Six of them lie just outside the module, on the wires that leave or enter it.
LABELS = [
    ((8, 393), "N", r"\rho", "right"),
    ((-4, 386), "W", r"\rho", "left"),
    ((28, 386), "E", r"\rho", "above"),
    ((60, 369), "E", r"\rho", "above"),
    ((58, 284), "E", r"\rho", "above"),
    ((108, 318), "E", r"\rho", "above"),
    ((250, 386), "W", r"\mu", "above"),
    ((160, 352), "W", r"\mu", "above"),
    ((195, 312), "N", r"\mu", "right"),
    ((232, 335), "E", r"\mu", "above"),
    ((246, 240), "N", r"\mu", "right"),
    ((144, 276), "N", r"\varsigma_1", "left"),
    ((116, 301), "W", r"\varsigma_1", "above"),
    ((229, 125), "N", r"\varsigma_1", "left"),
    ((229, 53), "N", r"\varsigma_1", "left"),
    ((93, 250), "N", r"\varsigma_2", "right"),
    ((110, 96), "N", r"\varsigma_2", "right"),
    ((122, 216), "W", r"\varsigma_3", "above"),
    ((212, 210), "N", r"\varsigma_3", "right"),
    ((148, 165), "W", r"\varsigma_3", "above"),
    ((229, 165), "N", r"\varsigma_3", "left"),
    ((-4, 199), "W", r"\partial_j", "left"),
    ((46, 199), "W", r"\partial_j", "above"),
    ((110, 184), "N", r"\partial_j", "right"),
    ((310, 386), "W", r"\mu", "right"),
    ((310, 199), "W", r"\partial_{j+1}", "right"),
    ((297, 156), "N", r"\partial_{j+1}", "left"),
    ((263, 80), "N", r"\varsigma_4", "right"),
    ((180, 29), "W", r"\varsigma_5", "above"),
    ((60, 12), "W", r"\mu^+", "above"),
    ((8, -4), "N", r"\mu^+", "right"),
]
# Gate centres. A split is entered from below, a veto from the right or the
# left with the vetoing signal from below; its exit and that of a merge are at
# the top.
SPLITS = [(8, 386), (42, 369), (178, 352), (212, 335), (144, 301), (178, 233),
          (93, 199), (212, 182), (246, 131)]
VETOES = [[(93, 216), (110, 165), (263, 114), (110, 29)], [(144, 318), (93, 284), (246, 148)]]
MERGES = [(178, 250), (246, 46)]
# Two places where extra cells at a bend of a wire change its delay.
TURNS = [(214, 65), (60, 351)]


class Film:
    """Three modules on a cylinder above their caps, under the layer above."""

    def __init__(self, rule, bits, layers=1):
        c = CIRCUITS[to_lean(rule)]
        self.rule, self.w, self.h = to_lean(rule), c["width"], c["height"]
        foot = [list(line) for line in c["foot"]]
        lit = [row[:] for row in foot]
        for y, x, bit in c["signal"]:
            lit[y - self.h][x] = ".#"[bit]
        caps = ["".join("".join((lit if b else foot)[y]) for b in bits) for y in range(len(foot))]
        rows = [line * 3 for line in c["block"]]
        # The line above the picture is held fixed at the resting lowest line.
        self.rows = [rows[-1]] + rows * layers + caps + ["." * (3 * self.w)] * 2
        self.stride = 3 * self.w + 2
        text = "".join(f"{s[-1]}{s}{s[0]}" for s in self.rows)
        self.state = int(text[::-1].replace(".", "0").replace("#", "1"), 2)
        self.top = self.state & ((1 << self.stride) - 1)
        n = len(self.rows) - 2
        column = ((1 << n * self.stride) - 1) // ((1 << self.stride) - 1)
        self.column = column << self.stride
        self.inner = column * ((1 << 3 * self.w) - 1) << (self.stride + 1)
        self.t, self.top_layer = 0, layers - 1

    def step(self):
        a = update(self.state, self.stride, self.rule, self.inner)
        a |= (a >> 3 * self.w) & self.column
        a |= ((a >> 1) & self.column) << (self.stride - 1)
        self.state, self.t = a | self.top, self.t + 1

    def cell(self, x, y):
        """A cell of the lowest layer, whose top left corner is the origin."""
        return self.state >> ((y + 1 + self.h * self.top_layer) * self.stride + x % (3 * self.w) + 1) & 1

    def window(self, box):
        x0, x1, y0, y1 = box
        return {(x, y) for y in range(y0, y1) for x in range(x0, x1) if self.cell(x, y)}


def neighbours(x, y):
    return (x - 1, y), (x + 1, y), (x, y - 1), (x, y + 1)


def holes(cells):
    """Dead cells with four live neighbours."""
    near = {q for p in cells for q in neighbours(*p)} - cells
    return {p for p in near if all(q in cells for q in neighbours(*p))}


def module(rule):
    return {(x, y) for y, line in enumerate(CIRCUITS[to_lean(rule)]["block"])
            for x, v in enumerate(line) if v == "#"}


def check_gates(rest):
    """The marked gates are all copies of four pictures, and the rest is wire."""
    w, h, r = 306, 391, range(-5, 6)
    picture = lambda x, y: {(i, j) for i in r for j in r if ((x + i) % w, (y + j) % h) in rest}
    covered = set()
    for centres in (SPLITS, *VETOES, MERGES):
        pattern = picture(*centres[0])
        assert sorted(centres) == [(x, y) for x in range(w) for y in range(h) if picture(x, y) == pattern]
        covered |= {((x + i) % w, (y + j) % h) for x, y in centres for i in r for j in r}
    for x, y in TURNS:
        covered |= {(x + i, y + j) for i in range(-9, 10) for j in range(-6, 7)}
    wrapped = lambda q: (q[0] % w, q[1] % h) in rest
    assert all(sum(map(wrapped, neighbours(*p))) == 2 for p in rest - covered)


DIRECTION = {"N": (0, -1), "S": (0, 1), "E": (1, 0), "W": (-1, 0)}


def check_module(rule=1696):
    """Evolve all triples. Return the films needed for the pictures of the gates."""
    c = CIRCUITS[to_lean(rule)]
    w, h, g, d = c["width"], c["height"], c["steps"], c["delay"]
    points = {p for (x, y), way, *_ in LABELS
              for p in ((x, y), (x + DIRECTION[way][0], y + DIRECTION[way][1]))}
    # The cells at which the two signals enter each veto.
    entries = [((x + side * 5, y), (x, y + 6)) for side, group in zip((1, -1), VETOES) for x, y in group]
    points |= {p for pair in entries for p in pair}
    for bits in TRIPLES:
        film, died = Film(rule, bits, layers=2), {}
        start = film.window((0, w, 0, h))
        assert start == module(rule)
        while film.t < g + d + 5:
            film.step()
            for p in points - set(died):
                if not film.cell(*p):
                    died[p] = film.t
            if film.t in (d, g + d):
                k = film.t // g
                row = list(bits)
                for _ in range(k):
                    row = [row[(j + 1) % 3] ^ (row[j] | row[(j + 2) % 3]) for j in range(3)]
                read = [film.cell(w * j + c["px"], h - 1 - h * k) ^ int(c["zero"]) for j in range(3)]
                assert read == row, (bits, k, read, row)
        # When both signals of a veto are present, the vetoing one comes first.
        assert all(died[q] < died[p] for p, q in entries if p in died and q in died)
        for (x, y), way, name, _ in LABELS:
            dx, dy = DIRECTION[way]
            a, b = died.get((x, y)), died.get((x + dx, y + dy))
            if SIGNALS[name](*bits):
                assert a is not None and b == a + 1, (bits, name, (x, y), a, b)
            else:
                assert a is b is None, (bits, name, (x, y), a, b)


# Close-ups: rule, input triple, centre, extent of the window, host steps of the
# three pictures (None: the end), title.
SCENES = [
    (1696, (1, 0, 0), (93, 199), (7, 7, 5, 9), (0, 539, 544), "split"),
    (1696, (1, 0, 0), (246, 46), (7, 7, 8, 6), (0, 850, 855), "merge"),
    (1696, (1, 0, 0), (110, 29), (7, 7, 8, 6), (0, 999, 1009), "veto, second signal absent"),
    (1696, (1, 1, 0), (110, 29), (7, 7, 8, 6), (770, 820, None), "veto, second signal present"),
    (3088, (1, 0, 0), (173, 464), (7, 7, 8, 6), (0, 298, 305), "XOR junction, one signal"),
    (3088, (1, 1, 0), (173, 464), (7, 7, 8, 6), (297, 298, None), "XOR junction, both signals"),
]
LAST = {1696: 1131, 3088: 420}
# The cell of the XOR junction that decides, marked by a diamond.
CORNER = (173, 464)


def scene(rule, bits, centre, extent, times):
    (x, y), (l, r, u, d) = centre, extent
    box = x - l, x + r + 1, y - u, y + d + 1
    film = Film(rule, bits)
    frames = [film.window(box)]
    while film.t < LAST[rule]:
        film.step()
        frames.append(film.window(box))
    return box, [frames[-1 if t is None else t] for t in times], frames


def rectangles(cells):
    """Cover the cells by maximal horizontal runs, then vertical ones."""
    left, out = set(cells), []
    for x, y in sorted(cells, key=lambda p: (p[1], p[0])):
        if (x, y) not in left or (x - 1, y) in left:
            continue
        n = 1
        while (x + n, y) in left:
            n += 1
        if n > 1:
            out.append((x, y, n, 1))
            left -= {(x + i, y) for i in range(n)}
    for x, y in sorted(left):
        if (x, y - 1) in left:
            continue
        n = 1
        while (x, y + n) in left:
            n += 1
        out.append((x, y, 1, n))
    return out


def fill(cells, style, indent="  "):
    parts = [f"({x},{y}) rectangle +({a},{b})" for x, y, a, b in rectangles(cells)]
    lines = [" ".join(parts[i:i + 4]) for i in range(0, len(parts), 4)]
    return f"{indent}\\fill[{style}] " + f"\n{indent}  ".join(lines) + ";"


HEAD = "% Written by data/draw_circuit54.py from lean/Rule54/Circuits/towers.json.\n"


def draw_module(rest):
    w, h, out = 306, 391, []
    a = out.append
    a(HEAD + r"\begin{tikzpicture}[x=1.15pt,y=-1.15pt,font=\small]")
    a(f"  \\draw[black!45,line width=.35pt] (0,0) rectangle ({w},{h});")
    for cx, cy in SPLITS:
        y = min(cy, h - 8)
        a(f"  \\draw[gate] ({cx - 7.5},{y - 7}) rectangle ({cx + 8.5},{y + 8});")
    for cx, cy in sum(VETOES, []):
        a(f"  \\draw[gate] ({cx + .5},{cy + .5}) circle[radius=9.5];")
    for cx, cy in MERGES:
        a(f"  \\draw[gate] ({cx - 12.5},{cy + 8.5}) -- ({cx + 13.5},{cy + 8.5}) -- ({cx + .5},{cy - 12.5}) -- cycle;")
    a(fill(rest, "black"))
    for (x, y), way, name, side in LABELS:
        dx, dy = DIRECTION[way]
        a(f"  \\draw[flow] ({x + .5 - 3 * dx},{y + .5 - 3 * dy}) -- ({x + .5 + 3.5 * dx},{y + .5 + 3.5 * dy});")
        gap = 1.5 if (side in ("left", "right")) == (dx == 0) else 7
        a(f"  \\node[{side}={gap}pt] at ({x + .5},{y + .5}) {{${name}$}};")
    a("\\end{tikzpicture}\n")
    text = "\n".join(out)
    styles = (r"gate/.style={black!55,line width=.5pt,fill=black!8}," "\n  "
              r"flow/.style={-{Stealth[length=5pt,width=4.5pt]},line width=1.2pt},inner sep=1pt")
    return text.replace(r"font=\small]", "font=\\small,\n  " + styles + "]", 1)


def draw_gates(scenes):
    out = [HEAD + r"\begin{tikzpicture}[x=4.2pt,y=-4.2pt,font=\footnotesize]"]
    a = out.append
    for i, (title, (x0, x1, y0, y1), pictures, start) in enumerate(scenes):
        column, row = i % 2, i // 2
        ox, oy = 55 * column, 18.5 * row
        a(f"  \\node[anchor=base west,inner sep=0pt] at ({ox},{oy - 1.2}) "
          f"{{\\textup{{({'abcdef'[i]})}} {title}}};")
        for k, cells in enumerate(pictures):
            a(f"  \\begin{{scope}}[shift={{({ox + 17 * k - x0},{oy - y0})}}]")
            a(fill(start - cells, "black!18", "    ")) if start - cells else None
            a(fill(cells, "black", "    "))
            a(f"    \\foreach \\i in {{{x0 + 1},...,{x1 - 1}}} \\draw[white,line width=.3pt] (\\i,{y0}) -- (\\i,{y1});")
            a(f"    \\foreach \\i in {{{y0 + 1},...,{y1 - 1}}} \\draw[white,line width=.3pt] ({x0},\\i) -- ({x1},\\i);")
            for x, y in sorted(holes(start)):
                if (x, y) in cells:
                    a(f"    \\fill[white] ({x + .5},{y + .5}) circle[radius=.26];")
                else:
                    a(f"    \\draw[line width=.4pt] ({x + .5},{y + .5}) circle[radius=.3];")
            if title.startswith("XOR"):
                style = "\\fill[white]" if CORNER in cells else "\\draw[line width=.4pt]"
                x, y = CORNER
                a(f"    {style} ({x + .5},{y + .1}) -- ({x + .9},{y + .5}) -- ({x + .5},{y + .9}) -- ({x + .1},{y + .5}) -- cycle;")
            a(f"    \\draw[black!45,line width=.3pt] ({x0},{y0}) rectangle ({x1},{y1});")
            a("  \\end{scope}")
    a("\\end{tikzpicture}\n")
    return "\n".join(out)


def count(cells, p):
    return sum(q in cells for q in neighbours(*p))


def check_scenes(films):
    """Check what the article says about the close-ups in terms of the local rule."""
    split, merge, free, stopped, one, both = films
    for film in films:
        # Only the marked cells and cells that were live before are ever born.
        assert {p for a, b in zip(film, film[1:]) for p in b - a} <= holes(film[0]) | film[0]

    def filled(film, hole, victim):
        """A birth at the hole gives the victim a fourth live neighbour, and it dies."""
        t = next(t for t, f in enumerate(film) if hole in f)
        assert count(film[t - 1], hole) == 3 and count(film[t], victim) == 4
        assert victim in film[t] and victim not in film[t + 1]

    filled(split, (93, 202), (93, 201))
    filled(split, (90, 199), (89, 199))
    filled(merge, (246, 45), (246, 44))
    filled(merge, (246, 47), (246, 44))
    assert all((249, 46) in f and count(f, (249, 46)) == 2 for f in merge)
    filled(free, (113, 29), (113, 28))
    rest = next(t for t in range(len(stopped)) if stopped[t] == stopped[t + 1] != stopped[0])
    assert (114, 29) in stopped[rest] and (114, 29) not in stopped[-1]
    assert count(stopped[rest], (113, 29)) == 2
    assert all((113, 29) not in f and count(f, (113, 29)) <= 2 for f in stopped[rest:])
    assert all((113, 28) in f and count(f, (113, 28)) == 2 for f in stopped[rest:])
    # The XOR junction of a rule without births.
    left, right, up, down = neighbours(*CORNER)
    assert all(b <= a for film in (one, both) for a, b in zip(film, film[1:]))
    t = next(t for t, f in enumerate(one) if CORNER not in f)
    assert {left, up, down} <= one[0] and right not in one[0]
    assert {q for q in neighbours(*CORNER) if q in one[t - 1]} == {up, down}
    t = next(t for t, f in enumerate(both) if left not in f)
    assert {left, down} <= both[t - 1] and not {left, down} & both[t]
    assert all(CORNER in f for f in both) and count(both[-1], CORNER) == 1


def main():
    if not __debug__:
        raise SystemExit("Run without -O")
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--dump", action="store_true", help="print the close-ups as text")
    args = ap.parse_args()
    rest = module(1696)
    check_gates(rest)
    check_module()
    scenes, films = [], []
    for rule, bits, centre, extent, times, title in SCENES:
        box, pictures, frames = scene(rule, bits, centre, extent, times)
        scenes.append((title, box, pictures, frames[0]))
        films.append(frames)
        if args.dump:
            x0, x1, y0, y1 = box
            for y in range(y0, y1):
                print("  ".join("".join(".#"[(x, y) in p] for x in range(x0, x1)) for p in pictures))
    check_scenes(films)
    files = {"fig-circuit1696.tex": draw_module(rest), "fig-gates.tex": draw_gates(scenes)}
    for name, text in files.items():
        path = FIGURES / name
        if args.check:
            if path.read_text() != text:
                raise SystemExit(f"{name} differs from the data")
        else:
            path.write_text(text)
    print("figures", "agree with" if args.check else "written from", "the data")


if __name__ == "__main__":
    main()
