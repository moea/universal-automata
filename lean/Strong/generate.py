"""Generate the large, host-specific path and spatial certificates."""

import argparse
from pathlib import Path

import road
import zones


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("host", choices=(453, 461), type=int)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    if not __debug__:
        parser.error("Run without -O")
    routes = road.Roads(args.host)
    args.out.mkdir(parents=True, exist_ok=True)
    (args.out / "HTable.lean").write_text(road.generate(routes.spans))
    (args.out / "Atlas.lean").write_text(zones.atlas(routes))


if __name__ == "__main__":
    main()
