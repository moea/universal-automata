"""Check the request and reply in section 6.2 of the finite-start paper."""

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


def check(host, build):
    plan = road.Roads(host)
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
    if build:
        table = (build / f"Rule{host}/HTable.lean").read_text()
        assert all(road.record(span) in table for span in request + spans)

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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", nargs="?", type=Path,
                        help="also compare both HTable files in this retained build")
    args = parser.parse_args()
    if not __debug__:
        parser.error("Run without -O")
    for host in (453, 461):
        check(host, args.build)


if __name__ == "__main__":
    main()
