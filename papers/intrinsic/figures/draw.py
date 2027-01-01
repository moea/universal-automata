"""Draw figures and a table of the intrinsic simulation papers from the data they show.

Run `python3 -B papers/intrinsic/figures/draw.py` from any directory. It writes
  fig-crossing.tex  the square of a crossing, from lean/Universal/CrossingData.lean
  fig-readout.tex   the patterns at a corner and the read-out of one entry, by running
                    the rule of data/search/grouping/family.py
  fig-layout.tex    the balanced layout for q = 2 and the pulses of one round, from
                    data/replay_balanced.py, after replaying all neighbourhoods
  fig-squares.tex   the 13 squares at even coordinates, and all 52 squares in
                    hexadecimal, from lean/Universal/CrossingData.lean
  fig-tile.tex      the gate of rule 3506 and its rows in hexadecimal, from
                    lean/Universal/Tiles/T3824.lean, after running rule 3506 on it
and stops if a run does not give the configurations stated in the papers.
"""
from ast import literal_eval
from itertools import product
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path[:0] = [str(ROOT / "data"), str(ROOT / "data/search/grouping")]
import family  # noqa: E402
import replay_balanced  # noqa: E402
import replay_rotations  # noqa: E402
import replay_tiles  # noqa: E402

NOTE = "% Written by papers/intrinsic/figures/draw.py\n"


def runs(cells):
    """Maximal horizontal runs (x, y, length) of a set of cells."""
    for x, y in sorted(cells, key=lambda c: c[::-1]):
        if (x - 1, y) not in cells:
            n = 1
            while (x + n, y) in cells:
                n += 1
            yield x, y, n


def crossing():
    source = (ROOT / "lean/Universal/CrossingData.lean").read_text()
    gates, h, v = literal_eval(re.search(r"\.cross, false, false => (.*)", source).group(1))
    on = lambda mask, x, y: mask >> (13*y + x) & 1
    out = [NOTE, r"\begin{tikzpicture}[x=.455cm,y=-.455cm,>=stealth,font=\small]", "\n"]
    grid = [(x, y) for y in range(13) for x in range(13)]
    for x, y, n in runs({(x, y) for x, y in grid if on(gates, x, y)}):
        out.append(rf"\fill[black!17] ({x-.5},{y-.5}) rectangle ++({n},1);" + "\n")
    for i in range(1, 13):
        out.append(rf"\draw[black!35,very thin] ({i-.5},-.5) -- ({i-.5},12.5) (-.5,{i-.5}) -- (12.5,{i-.5});" + "\n")
    for x, y in grid:
        if on(h, x, y):
            out.append(rf"\draw[blue!70!black,line width=1.3pt] ({x-.34},{y}) -- ++(.68,0);" + "\n")
        if on(v, x, y):
            out.append(rf"\draw[red!75!black,line width=1.3pt] ({x},{y-.34}) -- ++(0,.68);" + "\n")
    out.append(r"\draw[black!60] (-.5,-.5) rectangle (12.5,12.5);" + "\n")
    for i in range(0, 13, 2):
        out.append(rf"\node[font=\scriptsize,black!65] at ({i},13.1) {{${i}$}};" + "\n" if i != 6 else "")
        out.append(rf"\node[font=\scriptsize,black!65,left] at (-.5,{i}) {{${i}$}};" + "\n" if i != 6 else "")
    out += [r"\draw[->] (-1.5,6) node[left]{$a$} -- (-.55,6);", "\n",
            r"\draw[->] (12.55,6) -- (13.5,6) node[right]{$a$};", "\n",
            r"\draw[->] (6,-1.5) node[above]{$b$} -- (6,-.55);", "\n",
            r"\draw[->] (6,12.55) -- (6,13.5) node[below]{$b$};", "\n",
            r"\end{tikzpicture}%", "\n"]
    count = gates.bit_count(), h.bit_count(), v.bit_count()
    return "".join(out), f"{count[0]} gates, {count[1]} horizontal and {count[2]} vertical ones"


def readout():
    """The patterns at the corner, seen through a window of 4 x 4 cells."""
    names = dict(zip(range(5), ["o", r"\omega", "e", "n", "s"]))
    psi = {args: 5 for args in product(range(6), repeat=5)}
    psi[0, 1, 2, 3, 4] = 6
    frames = [family.join(family.SE(0, 1), family.NE(3, 2), family.SW(1, 4))]
    f = family.rule(7, psi)
    for t in range(2):
        frames.append(family.step(f, frames[-1]))
    assert frames[2] == family.join(family.SE(6), family.NE(3, 2), family.SW(1, 4))
    # the counters and the mover drawn on the left raise the values as the arrows say
    up = family.run
    assert all(up(f, family.join(family.SE(0), family.dot(*p, family.I1)), 1) == family.SE(1)
               for p in [(0, -1), (-1, 0)])
    assert all(up(f, family.join(family.NE(3, 2), family.dot(*p, family.I1)), 1) == family.NE(4, 2)
               for p in [(-1, -1), (0, 0)])
    assert up(f, family.join(family.NE(3, 2), family.dot(1, 0, family.I1)), 1) == family.NE(3, 3)
    assert up(f, family.join(family.NE(3, 2), family.dot(-1, -2, family.J2)), 3) == family.NE(3, 3)
    blue, grey, orange = "blue!16", "black!14", "orange!45"
    out = [NOTE, r"\begin{figure}[htbp]", "\n\\centering\n",
           r"\begin{tikzpicture}[x=.5cm,y=-.5cm,>=stealth,font=\small]", "\n"]

    def board(shift, title, content, arrows=()):
        out.append(rf"\begin{{scope}}[shift={{({shift},0)}}]" + "\n")
        for (x, y), (fill, text) in sorted(content.items()):
            if fill:
                out.append(rf"\fill[{fill}] ({x},{y}) rectangle ++(1,1);" + "\n")
            out.append(rf"\node at ({x+.5},{y+.5}) {{${text}$}};" + "\n")
        # a grid is drawn line by line, since the y axis points south
        lines = " ".join(f"({i},-2) -- ({i},2) (-2,{i}) -- (2,{i})" for i in range(-2, 3))
        out.append(rf"\draw[black!35,thin] {lines};" + "\n"
                   r"\draw[line width=1.1pt] (-2,0) -- (2,0) (0,-2) -- (0,2);" + "\n")
        out.extend(rf"\draw[red!75!black,thick,->] {a};" + "\n" for a in arrows)
        out.append(rf"\node[below] at (0,2.15) {{{title}}};" + "\n\\end{scope}\n")

    board(0, "raising $o$", {(0, 0): (blue, "o"), (0, -1): ("", "i_1"), (-1, 0): ("", "i_1")},
          ["(.5,-.15) -- (.5,.18)", "(-.15,.5) -- (.18,.5)"])
    board(4.9, "raising $n$ and $e$",
          {(0, -1): (blue, "n"), (1, -1): (blue, "e"), (-1, -1): ("", "i_1"), (0, 0): ("", "i_1"),
           (1, 0): ("", "i_1"), (-1, -2): ("", "j_2")},
          ["(-.15,-.5) -- (.18,-.5)", "(.5,.15) -- (.5,-.18)", "(1.5,.15) -- (1.5,-.18)",
           "(-.15,-1.5) -- (1.5,-1.5) -- (1.5,-.82)"])
    for t, frame in enumerate(frames):
        content = {}
        for cell, state in frame.items():
            if state[0] == "val":
                content[cell] = (orange, r"\psi") if state[1] == 6 else (blue, names[state[1]])
            elif state[0] == "act":
                content[cell] = (grey, names[state[1]] + "^*")
            else:
                content[cell] = (grey, rf"\scriptstyle\mathrm {state[0][0]}_{state[0][1]}")
        board(10.5 + 4.9*t, f"step {t}", content)
    out.append("\\end{tikzpicture}\n"
               r"""\caption{The four quadrants at the corner (thick lines) and the
patterns of the family~\eqref{eq:patterns}. Left: a counter $i_1$ raises the
value to which its arrow points at the next step, and the mover $j_2$ raises
$e$ in three steps. For the patterns $\mathrm{SW}(\omega,s)$ the picture is
reflected in the diagonal. Right: the read-out. The pullers $\mathrm N_1$ and
$\mathrm W_1$ copy $e$ and $s$ as active values, and at the second step the
cell $(0,0)$ shows $\psi=\psi(o,\omega,e,n,s)$.}\label{fig:readout}
\end{figure}
""")
    return "".join(out), "one entry read in two steps, six raising steps checked"


def square(gates, h, v):
    """The gates and the bits at rest of one 13 x 13 square, in the style of fig-crossing."""
    on = lambda mask, x, y: mask >> (13*y + x) & 1
    grid = [(x, y) for y in range(13) for x in range(13)]
    for x, y, n in runs({(x, y) for x, y in grid if on(gates, x, y)}):
        yield rf"\fill[black!19] ({x-.5},{y-.5}) rectangle ++({n},1);" + "\n"
    lines = " ".join(f"({i-.5},-.5) -- ({i-.5},12.5) (-.5,{i-.5}) -- (12.5,{i-.5})" for i in range(1, 13))
    yield rf"\draw[black!30,line width=.15pt] {lines};" + "\n"
    for mask, colour, dx, dy in ((h, "blue!70!black", .36, 0), (v, "red!75!black", 0, .36)):
        bars = " ".join(f"({x-dx:g},{y-dy:g}) -- ({x+dx:g},{y+dy:g})" for x, y in grid if on(mask, x, y))
        yield rf"\draw[{colour},line width=.75pt] {bars};" + "\n"
    yield r"\draw[black!65,line width=.3pt] (-.5,-.5) rectangle (12.5,12.5);" + "\n"


def squares():
    masks, names = replay_rotations.read(ROOT / "lean/Universal/CrossingData.lean")
    words = dict(cross="cross", fork="fork", **{"and": "and"}, join="join", only="straight", turn="turn", veto="veto")
    title = {op: words[op] if op == "cross" else words[op[:-1]] + ("$'$" if op[-1] == "B" else "") for op in names}
    out = [NOTE, r"\begin{figure}[htbp]", "\n\\centering\n",
           r"\begin{tikzpicture}[x=.262cm,y=-.262cm,font=\small]", "\n"]
    for i, op in enumerate(names):
        row, col = divmod(i, 4)
        out.append(rf"\begin{{scope}}[shift={{({14.6*col:g},{15.9*row:g})}}]" + "\n")
        out.extend(square(*masks[op, 0, 0]))
        out.append(rf"\node[above] at (6,-.5) {{{title[op]}}};" + "\n\\end{scope}\n")
    out.append("\\end{tikzpicture}\n"
               r"""\caption{The squares of the thirteen operations at even coordinates, at rest,
drawn as in \art[26]{fig:7}{Figure~7 of the article}: gates are shaded, and the bars mark
horizontal (blue) and vertical (red) bits equal to $1$. A prime denotes the
operation with exchanged ports. The signals enter in the middle of the west
and north sides and leave in the middle of the east and south
sides.}\label{fig:squares}
\end{figure}

\begin{table}[htbp]
\caption{The $52$ squares used in the formal proof. Here $i$ and $j$ are the
parities of the coordinates $X$ and $Y$ of the operation. The three masks give
the gates and the horizontal and vertical bits at rest. Each is a number below
$2^{169}$ in hexadecimal notation. Its binary digit of weight $2^{13y+x}$
belongs to the tile $(x,y)$, counted from the top left.}\label{tab:squares}
\centering\fontsize{5.6}{7.3}\selectfont\setlength{\tabcolsep}{2.6pt}
\begin{tabular}{@{}llrrr@{}}
\toprule
Operation & $ij$ & Gates & Horizontal bits & Vertical bits\\\midrule
""")
    for op in names:
        for i, j in product((0, 1), repeat=2):
            row = " & ".join(rf"\texttt{{{m:x}}}" for m in masks[op, i, j])
            out.append(f"{title[op] if (i, j) == (0, 0) else ''} & {i}{j} & {row}\\\\\n")
    out.append("\\bottomrule\n\\end{tabular}\n\\end{table}\n")
    return "".join(out), f"{len(masks)} triples of masks"


def layout():
    """The balanced layout for two states and every intersection passed by a pulse."""
    def f(o, w, e, n, s):
        # Banks' rule 3506, B34/S012o34
        live, corner = w + e + n + s, (w ^ e) & (n ^ s)
        return int(live >= 3 or (o == 1 and not (live == 2 and corner)))

    q = 2
    side, gates = replay_balanced.layout(q, f)
    replay_balanced.replay(q, f, product(range(q), repeat=5))
    name = {id(op): key for key, op in replay_balanced.OPERATIONS.items()}
    cross = (0, 1, 0, 1, 1)
    assert side == 164 and f(*cross) == 1
    bits = set().union(*(replay_balanced.predicted(q, f, 2, cross, t) for t in range(2*side)))
    out = [NOTE, r"\begin{figure}[htbp]", "\n\\centering\n",
           r"\begin{tikzpicture}[x=.083cm,y=-.083cm,font=\scriptsize]", "\n"]
    h = side//2
    for x in range(0, side, 20):
        out.append(rf"\draw[black!12,very thin] ({x},-1) -- ({x},{side}) (-1,{x}) -- ({side},{x});" + "\n")
        out.append(rf"\node[below,black!55] at ({x},{side}) {{{x}}};" + "\n")
    out.append(rf"\draw[black!55] (-.5,-.5) rectangle ({side-.5},{side-.5});" + "\n")
    for axis in (0, 1):
        cells = {(x, y) if axis == 0 else (y, x) for x, y, a in bits if a == axis}
        for p, line, n in runs(cells):
            colour = "red!70!black" if line % 2 else "blue!70!black"
            # an output leaves in the direction of its line, towards the next intersection
            a, b = (p - 1, p + n - 1) if line % 2 else (p, p + n)
            path = f"({a},{line}) -- ({b},{line})" if axis == 0 else f"({line},{a}) -- ({line},{b})"
            out.append(rf"\draw[{colour},line width=.55pt] {path};" + "\n")
    style = {"veto": r"\draw[fill=white,line width=.35pt] ({x},{y}) circle (1.15pt);",
             "fork": r"\fill ({x},{y}) circle (1.35pt);",
             "turn": r"\fill[black!70] ({x},{y}) +(-1.15pt,-1.15pt) rectangle +(1.15pt,1.15pt);",
             "join": r"\draw[fill=yellow!85!orange,line width=.35pt] ({x},{y}) +(-1.25pt,0) -- +(0,1.25pt) -- +(1.25pt,0) -- +(0,-1.25pt) -- cycle;",
             "stop": r"\draw[line width=.7pt] ({x},{y}) +(-1.3pt,0) -- +(1.3pt,0);"}
    count = 0
    for y in sorted(gates):
        for x in sorted(gates[y]):
            kind = name[id(gates[y][x])].rstrip("HV")
            out.append(style[kind].format(x=x, y=y) + "\n")
            count += 1
    M = 12
    columns = {"We": (2, 4), "St": (5, 7), "Ce": (8, 10), "Ra": (9, 13), "Re": (17, 19), "Pa": (18, 20),
               "Di": (22, 24), "No": (26, 28), "Tu": (14*q + 2*M + 1 - 2*7, 14*q + 2*M + 1),
               "Ea": (h + 2*q - 3, h + 2*q - 1), "So": (h + 4*q - 3, h + 4*q - 1)}
    level = dict(St=1, Ra=2, Pa=1, Di=2, So=1)
    for bundle, (a, b) in columns.items():
        lift = 4.6*level.get(bundle, 0)
        if lift:
            out.append(rf"\draw[black!45,very thin] ({(a+b)/2:g},-1.5) -- ({(a+b)/2:g},{-1.2-lift:g});" + "\n")
        out.append(rf"\node[inner sep=0pt] at ({(a+b)/2:g},{-3.2-lift:g}) {{$\mathsf{{{bundle}}}$}};" + "\n")
    rows = {"Own": (2, 4), "Store": (h + 2, h + 4), "Clear rails": (h + 2*q + 2,)*2,
            "Decode": (h + 2*q + 3, h + 2*q + 5), "Clear II": (h + 6*q + 2,)*2,
            "II": (h + 6*q + 3, h + 6*q + 3 + 22), "I": (h + 6*q + 2*M + 2, h + 6*q + 2*M + 16),
            "Clear I": (side - 10*q,)*2, "West": (side - 6*q - 3, side - 6*q - 1),
            "South": (side - 6*q, side - 6*q + 2), "Back": (side - 4*q - 3, side - 4*q - 1)}
    last = -9
    for label, (a, b) in sorted(rows.items(), key=lambda r: sum(r[1])):
        y = max((a + b)/2, last + 5)
        last = y
        out.append(rf"\draw[black!45,very thin] ({side},{(a+b)/2:g}) -- ({side+3},{y:g}) node[right,black,inner sep=1pt] {{{label}}};" + "\n")
    out.append("\\end{tikzpicture}\n"
               r"""\caption{The balanced layout for $q=2$, with the operations for Banks' rule
3506, drawn to scale: $L=164$, $h=82$, $m=2$, $\ell=1$, $K=3$ and $M=12$.
Filled circles are forks, filled squares turns, open circles vetoes, diamonds
joins and bars stops. All other intersections are crossings. The lines show
every bit equal to $1$ during one round for $(o,\omega,e,n,s)=(0,1,0,1,1)$, of
the first sweep in blue and of the second in red. The new state is $1$. The names of
the bundles and rows are those of
\art[22]{tab:balanced}{Table~4 of the article}.}\label{fig:layout}
\end{figure}
""")
    return "".join(out), f"{count} operations other than crossings"


def tile():
    rule, size, ticks, tab = replay_tiles.read_certificate(ROOT / "lean/Universal/Tiles/T3824.lean")
    stride = size + 2
    even = (False, False)
    unpack = lambda m, dx=0, dy=0: {(x + dx, y + dy) for y in range(-1, size + 1) for x in range(-1, size + 1)
                                    if m >> ((y+1)*stride + x + 1) & 1}
    inside = lambda c: 0 <= c[0] < size and 0 <= c[1] < size
    gate = unpack(tab["rest", (False, False, True)])
    assert all(map(inside, gate))
    left = tab["V0", even]
    right = tab["V0", (True, False)] << size
    top = tab["U0", even]
    bottom = tab["U0", (False, True)] << size*stride
    lines = unpack(left) | unpack(right) | unpack(top) | unpack(bottom)
    # Seam masks also contain the lines inside the tile, which must agree with it.
    edge = {c for c in lines if inside(c)}
    border = {(x, y) for x, y in gate if x in (0, size-1) or y in (0, size-1)}
    assert edge == border
    frame = lines - edge
    picture = gate | frame
    flips = {t: {c for c in unpack(m) if not inside(c)} for t, m in enumerate(tab["V1", even])}
    flips = {t: cells for t, cells in flips.items() if cells}
    assert flips == {2: {(-1, 25)}, 3: {(-1, 26)}}, flips

    def step(live):
        out = set()
        for y in range(size):
            for x in range(size):
                w, e, n, s = ((x-1, y) in live, (x+1, y) in live, (x, y-1) in live, (x, y+1) in live)
                count = w + e + n + s
                # B34/S012o34
                out |= {(x, y)} if (count != 2 or w == e if (x, y) in live else count > 2) else set()
        return out

    def run(signal):
        now = set(gate)
        for t in range(ticks):
            now = step(now | (frame ^ flips.get(t, set()) if signal else frame))
            assert signal or now == gate
        return now

    exits = {(65, 42), (66, 43), (42, 65), (43, 66)}
    assert run(False) == gate and run(True) == gate ^ exits and exits <= gate
    assert (28, 21) not in gate
    out = [NOTE, r"\begin{figure}[!htbp]", "\n\\centering\n",
           r"\begin{tikzpicture}[x=.172cm,y=-.172cm,font=\scriptsize]", "\n"]
    for colour, cells in (("black!80", gate - exits), ("blue!60", frame), ("red!85!black", exits)):
        for x, y, n in runs(cells):
            out.append(rf"\fill[{colour}] ({x},{y}) rectangle ++({n},1);" + "\n")
    for i in range(0, size + 1, 10):
        out.append(rf"\draw[black!45,very thin] ({i},-1) -- ({i},{size+1}) (-1,{i}) -- ({size+1},{i});" + "\n")
        out.append(rf"\node[above] at ({i+.5},-1) {{{i}}}; \node[left] at (-1,{i+.5}) {{{i}}};" + "\n")
    out.append(rf"\draw[black!60] (-1,-1) rectangle ({size+1},{size+1}) (0,0) rectangle ({size},{size});" + "\n")
    out.append(r"\draw[red!85!black,thick] (-1.35,24.65) rectangle (.35,27.35) (28,21) rectangle ++(1,1);" + "\n")
    rows = [f"{sum(1 << (size - x) for x in range(-1, size + 1) if (x, y) in picture):018X}"
            for y in range(-1, size + 1)]
    out.append("\\end{tikzpicture}\n\n\\smallskip\n{\\fontsize{6.6}{7.9}\\selectfont\n"
               "\\begin{tabular}{@{}*{4}{r@{\\enspace}l@{\\qquad}}@{}}\n")
    high = (len(rows) + 3)//4
    for i in range(high):
        cells = [(i + j*high - 1, rows[i + j*high]) for j in range(4) if i + j*high < len(rows)]
        out.append(" & ".join(rf"${y}$ & \texttt{{{r}}}" for y, r in cells) + "\\\\\n")
    out.append("\\end{tabular}}\n"
               r"""\caption{The gate of rule 3506 at even coordinates, at rest. Live cells are
dark, those of the frame blue. The signal enters in the marked cells at the
left edge. The four red cells die when the gate fires, and the marked cell
$(28,21)$, dead here, is live in a pass. Below, the same picture row by row,
from $y=-1$ to $y=69$: each row of $71$ cells, from $x=-1$ to $x=69$, is a
binary number with its last cell in the last place, in hexadecimal
digits.}\label{fig:tile}
\end{figure}
""")
    return "".join(out), f"{len(gate)} live cells; rest kept and 4 exit cells changed after {ticks} steps"


if __name__ == "__main__":
    for name, draw in (("crossing", crossing), ("readout", readout), ("squares", squares),
                       ("layout", layout), ("tile", tile)):
        text, summary = draw()
        (HERE / f"fig-{name}.tex").write_text(text)
        print(f"fig-{name}.tex: {summary}")
