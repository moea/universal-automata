"""Build the drawing of the zone controller on its own Lean import path.

The physical modules are those of the serial drawing. StationLayout and
PortLayout take the numbers of this controller from design.py."""
from pathlib import Path

from Serial import geometry, physical, ports
from Serial.build import COMMON, HOST, compare, sources
from Serial.design import ZONE
from Zone import logic
import serial_routes
from serial_routes_check import proof_sources

HERE = Path(__file__).resolve().parent


def generate_zone(rule, out):
    compare((("ZoneLogicTable", logic.table()), ("ZoneLogicRaw", logic.raw())), HERE,
            "lean/Strong/Zone/logic.py")
    assert (logic.REGS, logic.GATES, logic.FIRST - 3) == (ZONE.registers, ZONE.gates, ZONE.first_pin)
    assert logic.OUT == dict(halt=ZONE.halt, write=ZONE.write, probe=ZONE.probe)
    routes = serial_routes.generate(rule, logic.net, out, ZONE)
    proof_sources(out, HERE.parent / f"{ZONE.cuts}.lean")
    physical.gates(routes, out, ZONE)
    physical.contacts(routes, out, ZONE)
    physical.fixed_parts(rule, out)
    physical.observe(out, "ZoneLine", "ZoneTerminal")
    ports.generate(rule, out, ZONE.loader, modules=())
    geometry.generate(rule, out, ZONE.loader)
    return sources(rule, out, {"Common": COMMON, "Host": HOST},
                   extra=[(HERE, {"PortLayout": "Serial", "StationLayout": "Serial"})])
