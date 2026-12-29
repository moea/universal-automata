"""Build the serial drawing on its own Lean import path.

Original and serial installations specialize several of the same modules.
A generated source takes precedence over a template. Only sources in the
transitive closure of the serial audit are compiled.
"""
from pathlib import Path

from Serial import geometry, logic, ports, physical
import serial_routes
from serial_routes_check import proof_sources

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def generate_serial(rule, out):
    if not __debug__:
        raise SystemExit("Run without -O")
    for name, src in (("LogicTable", logic.table()), ("LogicRaw", logic.raw())):
        if src != (HERE / f"{name}.lean").read_text():
            raise SystemExit(f"Regenerate {name} with python3 -B lean/Strong/Serial/logic.py")
    routes = serial_routes.generate(rule, logic.net, out)
    proof_sources(out)
    physical.gates(routes, out)
    physical.contacts(routes, out)
    physical.fixed_parts(rule, out)
    physical.observe(out)
    ports.generate(rule, out)
    geometry.generate(rule, out)
    files = {"OnePort": ROOT / "OnePort.lean"}
    for folder in (ROOT / "Common", ROOT / f"Rule{rule}", HERE, out):
        for path in folder.glob("*.lean"):
            files[path.stem] = path
    return files
