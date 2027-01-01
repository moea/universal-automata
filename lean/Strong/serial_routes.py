"""Generate the single-diagonal routing tables for both hosts.

With --zone route the zone controller in place of the doubling controller.

The output directory must be new. Run serial_routes_check.py on the result
to check the route geometry in Lean, separately from the nine-line layouts.
"""

import argparse
from pathlib import Path

import layout
import road
from route_example import duration
from serial_netlist import SerialCircuit
from Serial.design import DOUBLING, ZONE
from zone_netlist import ZoneCircuit
import zones


def generate(host, circuit, out, design=DOUBLING):
    routes = road.Roads(host, circuit)
    graph = routes.g
    # Lock the device count and check that the 12-bit atlas ranks fit.
    assert (len(graph.kind), len(graph.links), len(routes.spans)) == \
        (design.stations, design.links, design.spans)
    assert all(row == design.loader_row * layout.S for _, row in routes.load.values())
    assert len(graph.links) <= 4096
    assert graph.banks == ["line"] and len(routes.through) == 2
    assert all(j == 0 for j, *_ in routes.through)
    assert [graph.links[i][0].role for _, _, _, _, i in routes.through] == ["reply", "straight"]
    assert tuple(i for _, _, _, _, i in routes.through) == design.crossings
    for _, _, start, stop, ops, a, b in routes.spans:
        assert start[3] + sum(map(duration, ops)) == stop[3]
        if isinstance(a, layout.End) and a.owner == "line":
            assert (a.role, a.lag, start[3]) == ("reply", 0, 128 - layout.BOOT)
        if isinstance(b, layout.End) and b.owner == "line":
            assert b.role in ("probe", "top", "bottom") and b.lag == 1
            assert stop[3] == layout.Q - 128 - layout.BOOT

    print(f"Rule {host} with {len(graph.kind)} devices, {len(graph.links)} links, "
          f"{len(routes.spans)} spans and {len(routes.through)} crossings")
    out.mkdir()
    (out / "HTable.lean").write_text(road.generate(routes.spans))
    (out / "Atlas.lean").write_text(zones.atlas(routes))
    return routes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path, help="new directory for both layouts")
    parser.add_argument("--zone", action="store_true", help="route the zone controller")
    args = parser.parse_args()
    if not __debug__:
        parser.error("Run without -O")
    if args.out.exists():
        parser.error("Use a new directory to avoid overwriting a retained build")
    args.out.mkdir(parents=True)
    circuit = (ZoneCircuit if args.zone else SerialCircuit)().build().graph()
    for host in (453, 461):
        generate(host, circuit, args.out / f"Rule{host}", ZONE if args.zone else DOUBLING)


if __name__ == "__main__":
    main()
