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

# The modules that every single-diagonal installation specializes.
COMMON = physical.CONTACT_MODULES | {
    "FastSeed", "GateDrawing", "GateLoad", "GateReality", "GateTable",
    "HRef", "HScan", "Interior", "Patch", "PortBanks", "PortDrawing",
    "PortFabric", "PortFence", "PortGuard", "PortMove", "PortPins", "RunBeacon",
}
HOST = {"GateAisle", "Literal"}


def sources(rule, out, generated, extra=()):
    """Each shadowed name must have the expected owner on both sides.

    extra lists further folders with the modules that they may replace, given
    as a map from module name to the folder that owns the replaced file."""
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
    for folder, owners in extra:
        select(folder, {n: folders[src] for n, src in owners.items()})
    expected = {n: folders[src] for src, names in generated.items() for n in names}
    if len(expected) != sum(map(len, generated.values())):
        raise ValueError("A generated module shadows more than one owner")
    select(out, expected)
    return files


def compare(modules, folder, command):
    """The generated logic files are kept in the repository."""
    if not __debug__:
        raise SystemExit("Run without -O")
    for name, src in modules:
        if src != (folder / f"{name}.lean").read_text():
            raise SystemExit(f"Regenerate {name} with python3 -B {command}")


def generate_serial(rule, out):
    compare((("LogicTable", logic.table()), ("LogicRaw", logic.raw())), HERE,
            "lean/Strong/Serial/logic.py")
    routes = serial_routes.generate(rule, logic.net, out)
    proof_sources(out)
    physical.gates(routes, out)
    physical.contacts(routes, out)
    physical.fixed_parts(rule, out)
    physical.observe(out)
    ports.generate(rule, out)
    geometry.generate(rule, out)
    return sources(rule, out, {"Common": COMMON, "Host": HOST, "Serial": set(ports.MODULES)})
