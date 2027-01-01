"""Simulate the devices printed in the supplement for finite starts.

The hexadecimal rows, and the places, frames and arrival steps of the devices in
the corners, blocks and leading stages, are read from the LaTeX source. The
identities are transcribed below. Each part is simulated for rules 595 and 603,
with and without an incoming packet.
"""
import re

from controller import ROOT, rows

BIRTH = {595: {"0", "2a"}, 603: {"0", "2a", "2o"}}
SURVIVAL = {"0", "1", "2a"}
H = {(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 4)}
WIDE = H | {(4, 3), (4, 5), (5, 4), (5, 6)}
TURN = {(x, y) for y, row in enumerate(({3}, {2, 4}, {1, 3}, {0, 2, 4}, {1, 3})) for x in row}
G = {(-2, 0), (-1, -1), (-1, 1), (0, 0), (1, -1), (1, 1), (2, 0)}
# A frame is the image of the two unit vectors.
FRAME = {"I": ((1, 0), (0, 1)), "-I": ((-1, 0), (0, -1)), "X": ((-1, 0), (0, 1)),
         "Y": ((1, 0), (0, -1)), "Z": ((0, 1), (1, 0)), "-Z": ((0, -1), (-1, 0)),
         "J": ((0, -1), (1, 0)), "J^{-1}": ((0, 1), (-1, 0))}


def act(frame, cell):
    (a, b), (c, d) = FRAME[frame]
    return a*cell[0] + c*cell[1], b*cell[0] + d*cell[1]


def compose(outer, inner):
    image = tuple(act(outer, v) for v in FRAME[inner])
    return next(name for name, value in FRAME.items() if value == image)


def add(p, q):
    return p[0] + q[0], p[1] + q[1]


def place(p, frame, cells):
    return {add(p, act(frame, cell)) for cell in cells}


def run(cells, ticks, rule, radius=None):
    """The cells that differ from the uniform orbit after an even number of ticks.
    With a radius, they have to stay within this taxicab distance of the origin."""
    cells, background = set(cells), 0
    for _ in range(ticks):
        near = {add(c, d) for c in cells for d in ((0, 0), (1, 0), (-1, 0), (0, 1), (0, -1))}
        after = set()
        for x, y in near:
            n, s, e, w = (background ^ (p in cells)
                          for p in ((x, y + 1), (x, y - 1), (x + 1, y), (x - 1, y)))
            case = str(n + s + e + w)
            if case == "2":
                case += "o" if n == s else "a"
            live = background ^ ((x, y) in cells)
            if (case in (SURVIVAL if live else BIRTH[rule])) == background:
                after.add((x, y))
        cells, background = after, 1 - background
        if radius is not None and any(abs(x) + abs(y) > radius for x, y in cells):
            raise ValueError("A cell leaves the stated region")
    return cells


def check(condition, text):
    if not condition:
        raise ValueError(f"{text} fails")


def printed_cells():
    """The resting configurations, from their hexadecimal rows."""
    source = (ROOT / "papers/finite-start/supplement.tex").read_text()
    result, name, x = {}, None, None
    for device, x0, y, text in rows(source, r"\label{app:branch}"):
        y = y.strip("$")
        if not re.fullmatch(r"-?\d+", y):
            continue
        if device:
            name, x = re.search(r"\$([^$]+)\$", device)[1], int(x0.strip("$"))
        for k, row in enumerate(re.search(r"\{([0-9a-f ]+)\}", text)[1].split()):
            result.setdefault(name, set()).update(
                (x + i, int(y) + k) for i in range(4*len(row)) if int(row, 16) >> i & 1)
    return result


def printed_places():
    """The parts of the table of devices. Entries may contain the letters n and u."""
    source = (ROOT / "papers/finite-start/supplement.tex").read_text()
    parts = {}
    for mark in ("% devices 1", "% devices 2"):
        body = source.split(mark, 1)[1].split(r"\bottomrule", 1)[0]
        for line in body.splitlines():
            if match := re.match(r"\\multicolumn\{4\}\{[^}]*\{\}l@\{\}\}\{(.*)\}\\\\", line):
                part = parts.setdefault(match[1], [])
            elif line.startswith("$"):
                device, where, frame, step = (c.strip().strip("$") for c in line[:-2].split("&"))
                part.append((device, where, frame, step))
    return parts


def value(text, n, u):
    """A sum of integers, n, u and 2n."""
    total = 0
    for sign, factor, name in re.findall(r"([+-]?)(\d*)([nu]?)", text):
        if factor or name:
            total += (-1 if sign == "-" else 1)*int(factor or 1)*{"": 1, "n": n, "u": u}[name]
    return total


def main():
    cells = printed_cells()
    L, veto = cells["L"], cells["G'"]
    check(sorted(map(len, (L, TURN, WIDE))) == [10, 11, 16], "The number of cells")
    odd = {595: cells["K_{595}"] | {(5 - x, 13 - y) for x, y in veto},
           603: cells["K_{603}"] | {(x - 9, y + 14) for x, y in G}}
    # name: cells, input, output, frame of the output, memory steps
    device = {"T": (TURN, (-10, -11), H, (10, -9), H, "Y", 22),
              "+": (L, (-13, -8), H, (-11, 12), WIDE, "J^{-1}", 24),
              "-": (TURN, (-14, -15), WIDE, (8, -7), H, "Y", 24),
              "A_{595}": (odd[595], (0, 0), H, (45, 31), H, "I", 48),
              "A_{603}": (odd[603], (-24, -17), H, (-27, 6), H, "X", 48)}
    reach = {"+": 34, "-": 29}
    for rule in (595, 603):
        check(run(WIDE, 2, rule) == place((1, 1), "I", WIDE), "The flight of the wide particle")
        for name, (body, enter, packet, leave, result, frame, steps) in device.items():
            if name.startswith("A") and str(rule) not in name:
                continue
            check(run(body, 4, rule) == body, f"The period of {name}")
            check(run(body | place(enter, "I", packet), 2*steps, rule, reach.get(name)) ==
                  body | place(leave, frame, result), f"The identity of {name}")
    for bit in (0, 1):
        for name, rule, steps, enter, leave in (
                ("G'", 595, 24, ((-12, -12), "I"), (((10, -16), "Y"),)),
                ("K_{595}", 595, 48, ((0, 0), "I"), (((-5, 27), "X"), ((45, 31), "I"))),
                ("K_{603}", 603, 20, ((-10, -3), "I"), (((-13, -8), "X"), ((-10, 11), "Z")))):
            body = cells[name]
            check(run(body | place(*enter, H if bit else ()), 2*steps, rule) ==
                  body.union(*(place(*p, H if bit else ()) for p in leave)), f"The identity of {name}")
            check(not bit or name != "G'" or
                  run(body | place(*enter, H) | place((-10, 6), "Y", H), 48, rule) ==
                  run(body | place((-10, 6), "Y", H), 48, rule) == body, "The veto")

    def part(rows, rule, begin, end, frame, total, n=0, u=0):
        """Follow the packet through the devices, then simulate the whole part."""
        at, now, step, rest = begin, "I", 0, []
        for name, where, turn, arrival in rows:
            p = tuple(value(c, n, u) for c in where.strip("()").split(","))
            body, enter, packet, leave, result, out, steps = device[name]
            target = add(p, act(turn, enter))
            direction = act(now, (1, 1))
            flight = (target[0] - at[0])*direction[0]
            check(now == turn and flight >= 0 and
                  add(at, tuple(flight*c for c in direction)) == target, "The flight to a device")
            step += flight
            check(step == value(arrival, n, u), "The printed step")
            rest.append((p, turn, body, step))
            step, at, now = step + steps, add(p, act(turn, leave)), compose(turn, out)
        direction = act(now, (1, 1))
        flight = (end[0] - at[0])*direction[0]
        check(now == frame and step + flight == total and
              add(at, tuple(flight*c for c in direction)) == end, "The exit")

        def resting(time):
            return set().union(*(place(p, f, body if (time - s) % 2 == 0 else run(body, 2, rule))
                                 for p, f, body, s in rest))
        for bit in (0, 1):
            check(run(resting(0) | (place(begin, "I", H) if bit else set()), 2*total, rule) ==
                  resting(total) | (place(end, frame, H) if bit else set()), "A part")

    parts = printed_places()
    corners = {"1": ((256, -256), "Y", 514), "2": ((-256, 256), "J^{-1}", 520),
               "3": ((256, -256), "J", 696), "4": ((-256, 256), "X", 702)}
    count = 0
    for rule in (595, 603):
        for name, rows_ in parts.items():
            if name.startswith("Corner"):
                part(rows_, rule, (-256, -256), *corners[name[-1]])
            elif name == "Ordinary block":
                for n, u in ((128, 0), (140, 64), (131, 3), (200, 0)):
                    part(rows_, rule, (u, u), (512, 512), "I", 512 - u + 60 + 2*n, n, u)
            elif "p=512" in name or str(rule) in name:
                part(rows_, rule, (-64, -64), (576, 576), "I", 640 + (512 if "512" in name else 511))
            else:
                continue
            count += 1
    check(count == 14, "The number of printed parts")
    print("The printed devices, corners, blocks and leading stages satisfy their identities "
          "for rules 595 and 603.")


if __name__ == "__main__":
    main()
