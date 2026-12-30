"""Build the serial drawing on its own Lean import path.

Original and serial installations specialize several of the same modules.
Only explicit replacements may shadow a template.
"""
from pathlib import Path

from Serial import geometry, logic, ports, physical
import serial_routes
from serial_routes_check import proof_sources

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent

GENERATED = {
    "Common": physical.CONTACT_MODULES | {
        "FastSeed", "GateDrawing", "GateLoad", "GateReality", "GateTable",
        "HRef", "HScan", "Interior", "Patch", "PortBanks", "PortDrawing",
        "PortFabric", "PortFence", "PortGuard", "PortMove", "PortPins", "RunBeacon",
    },
    "Host": {"GateAisle", "Literal"},
    "Serial": {"PortLayout", "SerialLoader", "SerialPacketCount", "SerialPackets", "SerialPorts"},
}


def sources(rule, out):
    """Each shadowed name must have the expected owner on both sides."""
    files = {"OnePort": ROOT / "OnePort.lean"}
    host = ROOT / f"Rule{rule}"
    folders = {"Common": ROOT / "Common", "Host": host, "Serial": HERE}

    def select(folder, expected):
        layer = {p.stem: p for p in folder.glob("*.lean")}
        replaced = {n: files[n].parent for n in layer.keys() & files.keys()}
        if replaced != expected:
            wrong = {n for n in replaced.keys() | expected.keys()
                     if replaced.get(n) != expected.get(n)}
            raise SystemExit(f"Unexpected template replacements in {folder}: {sorted(wrong)}")
        files.update(layer)

    select(folders["Common"], {})
    select(host, {})
    select(HERE, {"PortLayout": host, "StationLayout": folders["Common"]})
    expected = {n: folders[src] for src, names in GENERATED.items() for n in names}
    if len(expected) != sum(map(len, GENERATED.values())):
        raise ValueError("A generated module shadows more than one owner")
    select(out, expected)
    return files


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
    return sources(rule, out)
