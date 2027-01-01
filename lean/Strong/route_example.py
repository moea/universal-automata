"""Replay the routes of the variant with nine diagonals or the feedback and marker checks in §§6–7."""

import argparse
from collections import Counter
from pathlib import Path

import layout
import road
from layout import Q, S


def duration(instruction):
    """Elapsed memory steps, measured independently of the span endpoints."""
    match instruction:
        case ("line", length):
            return length
        case ("pack", delay):
            return 64 + 512 * (layout.R + 1) + delay
        case ("turn", a, b):
            return layout.corner(a, b)[0] // 2
    raise ValueError(f"Unknown instruction {instruction}")


def check_layout(plan, build):
    """Check the delay count and both handovers at every memory crossing."""
    delays = Counter()
    handovers = Counter()
    dx, dy = plan.tx
    for link, _, start, end, instructions, source, target in plan.spans:
        delays[link] += sum(op[0] == "pack" for op in instructions)
        for crossing, point, dt in ((source, start, 128), (target, end, -128)):
            if isinstance(crossing, layout.End):
                continue
            line, time, column, rotation, bus = crossing
            assert bus == link
            # Before translation the centre anchor has i=c+1/2 and j=h+1/2.
            height = (line + 1) * 40 * S
            x, y = column + height + 1, column - height
            step = {"cw": -1, "ccw": 1}[rotation] * dt
            assert point == (dx + x + step, dy + y - step, rotation, 16 + time + dt)
            handovers[crossing, dt] += 1
    assert delays == Counter({i: 2 for i in range(len(plan.g.links))})
    assert handovers == Counter((w, dt) for w in plan.through for dt in (-128, 128))
    if build:
        table = build / f"Rule{plan.host}/HTable.lean"
        assert table.read_text() == road.generate(plan.spans), table
    print(f"Rule {plan.host} verified {sum(delays.values())} packed delays "
          f"and {len(plan.through)} crossing anchors")


def check(host, build):
    plan = road.Roads(host)
    check_layout(plan, build)
    grid = plan.g
    assert Q == 1 << 176 and S == 1 << 132
    assert (len(grid.kind), len(grid.links), len(plan.through), len(plan.spans)) == (
        1292, 1936, 161, 2097)
    assert grid.when["detector"] == 33096 * Q // 65536

    # Request in the preceding slot. Generated timestamps count from tick zero.
    _, probe = grid.links[755]
    assert (probe.owner, probe.role, probe.lag) == ("aV", "probe", 1)
    assert plan.port(probe)[0] == Q - 2
    request = [span for span in plan.spans if span[0] == 755]
    assert request[-1][3][3] - 16 == Q - 128

    # Reply from the validity line to the inhibitory input of v359.
    link = 734
    source, gate = grid.links[link]
    assert (source.owner, source.role) == ("aV", "reply")
    assert (gate.owner, gate.role, gate.lag) == ("v359", "A", 0)
    assert plan.ids[source] == 54
    x, d = grid.trunk[link], grid.when[gate.owner]
    assert x == 1287 * Q // 4096 and d == 31879 * Q // 65536
    spans = [span for span in plan.spans if span[0] == link]
    assert [span[1] for span in spans] == [54] * 3
    c1, c0 = x + 55 * S - 9992, x + 95 * S - 9992
    through = [(j, t, c, m) for j, t, c, m, k in plan.through if k == link]
    assert through == [(1, c1, 47 * S, "cw"), (0, c0, 47 * S, "cw")]
    port = (Path(__file__).parent / f"Rule{host}/PortLayout.lean").read_text()
    for _, time, column, rotation in through:
        assert f"⟨{time},{column},.{rotation},{link}⟩" in port
        assert 32 * abs(column) <= Q
        assert 5 * Q // 16 + 128 <= time <= 7 * Q // 16 - 128

    bounds = [128, c1 - 128, c1 + 128, c0 - 128, c0 + 128, d - 128]
    assert [span[k][3] - 16 for span in spans for k in (2, 3)] == bounds
    counts = Counter()
    for _, _, start, end, instructions, _, _ in spans:
        assert start[3] + sum(map(duration, instructions)) == end[3]
        counts.update(op[0] for op in instructions)
    assert counts["turn"] == (4 if host == 453 else 5) and counts["pack"] == 2
    print(f"Rule {host} verified links 755 and 734")
    print(f"  Crossing centres {c1}, {c0}")
    print(f"  Reply instructions {dict(counts)}")


def check_serial(host, build):
    """Recover both crossing times and two decisions in the rectangle index."""
    from Serial import logic
    import zones

    plan = road.Roads(host, logic.net)
    check_layout(plan, build)
    pitch = Q // 65536
    assert pitch == zones.pitch
    assert plan.g.when["detector"] == 31916 * pitch
    assert (len(plan.g.links), len(plan.spans)) == (974, 976)
    check_feedback(plan, pitch)
    check_marker(plan)
    leads = {i: end.role for i, pair in enumerate(plan.g.links)
             for end in pair if end.owner == "line"}
    assert leads == {190: "reply", 396: "probe", 972: "top", 973: "bottom"}
    first = 20528 * pitch + 35 * S - 9992
    second = 45552 * pitch + 50475 * S + (-7 if host == 453 else 7)
    assert plan.through == [(0, first, 27 * S, "cw", 190),
                            (0, second, -27 * S, "ccw", 973)]
    assert 32 * 27 * S < Q
    assert 5 * Q // 16 + 128 < first < 7 * Q // 16 - 128
    assert 11 * Q // 16 + 128 < second < 13 * Q // 16 - 128

    boxes = list(zones.boxes(plan))
    tree = zones.bvh([b for b in boxes if b[-1]])
    assert boxes[0][4] == 0 and boxes[0][2] < -100 * S
    assert tree[2][0][0] > 36000 * S
    assert zones.query(tree[2], boxes[0]) == 1

    def shared(link):
        return [b for b in boxes if b[4] == link and not b[-1]]

    assert any(max(a[0], b[0]) <= min(a[2], b[2]) and max(a[1], b[1]) <= min(a[3], b[3])
               for a in shared(0) for b in shared(1))
    assert [plan.g.trunk[i] // pitch for i in (0, 1)] == [45072, 30721]
    print(f"Rule {host} verified serial crossings 190 and 973, pruning and phases 45072, 30721")


def check_feedback(plan, pitch):
    """Follow the phase-counter feedback across one slot boundary (supplement, §A.5)."""
    grid = plan.g
    assert grid.net["veto"][0] == ["v0", "p5", "1"]
    assert grid.net["registers"]["p0"] == "v0"
    assert grid.links[382] == (layout.End("v0", "out"), layout.End("p0", "B", 1))
    assert grid.when["v0"] == 31250 * pitch
    assert grid.trunk[382] == 45168 * pitch
    assert grid.when["p0"] == 30722 * pitch
    [(link, signal, start, end, ops, _, _)] = [s for s in plan.spans if s[0] == 382]
    assert signal == 32 and link == 382
    assert start[3] == 16 + 31250 * pitch + 128
    assert end[3] == 16 + Q + 30722 * pitch - 128
    assert end[2] == ("eye" if plan.host == 453 else "ccw")
    assert start[3] + sum(map(duration, ops)) == end[3]
    assert sum(op[0] == "pack" for op in ops) == 2
    print(f"Rule {plan.host} verified feedback on link 382 through phase 45168")


def check_marker(plan):
    """Calculate the bound R from MarkerSupport.span_bound on the compiled table.

    GateGuard.region encloses a straight leg by both endpoints plus 11
    and every other leg by its entry plus 2^106 in doubled coordinates.
    These boxes are distinct from the tighter packing boxes in zones.py.
    """
    frames = {name: m for m, name in road.frames.items()}
    radius = legs = 0
    for _, _, (x, y, mode, time), stop, ops, *_ in plan.spans:
        frame = frames[mode]
        for op in ops:
            legs += 1
            # max(|x+y|, |x-y|) = |x|+|y|.
            start = abs(x) + abs(y)
            if op[0] == "line":
                time, (x, y), frame = road.advance((time, (x, y), frame), op[1])
                bound = max(start, abs(x) + abs(y)) + 11
            else:
                bound = start + 2**106
                if op[0] == "pack":
                    span = 64 + 512 * (layout.R + 1)
                    time, (x, y), frame = road.advance((time, (x, y), frame), span)
                    time += op[1]
                else:
                    assert op[0] == "turn"
                    ticks, displacement, turn = layout.corner(*op[1:])
                    time += ticks // 2
                    x, y = layout.offset((x, y), layout.apply(frame, displacement))
                    frame = layout.compose(frame, turn)
            radius = max(radius, bound)
        assert (x, y, road.frames[frame], time) == stop
    assert legs == {453: 12090, 461: 12038}[plan.host]
    assert radius < 2**149
    # MarkerSupport.reference_support, then MarkerOrbit.Clearance.
    reference = max(radius, Q) + 300
    spacing = 2**180 + 1
    assert Q == 2**176 and 10 * (reference + 20) < spacing and spacing % 2 == 1
    print(f"Rule {plan.host} checked {legs} guard boxes, R = {radius} < 2^149, L = 2^180 + 1")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", nargs="?", type=Path,
                        help="also compare both HTable files in this retained build")
    parser.add_argument("--serial", action="store_true", help="check the one-line drawing")
    args = parser.parse_args()
    if not __debug__:
        parser.error("Run without -O")
    for host in (453, 461):
        (check_serial if args.serial else check)(host, args.build)


if __name__ == "__main__":
    main()
