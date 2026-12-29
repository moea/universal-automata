"""Instantiate the finite-start clearance proofs for the serial layout.

The detector stays at station 1. Recheck every route against the new timing
table, two loader lanes and the single bank. The kernel can check the route
batches in parallel.
"""

from pathlib import Path
import re


STRONG = Path(__file__).resolve().parents[1]
COMMON = STRONG / "Common"


def drawing(out, name, pieces):
    """Specialize one of the three clearance checks to the new route table."""
    source = (COMMON / f"{name}.lean").read_text()
    source = source.replace("Fin 9", "Fin 1").replace("all nine memory components", "the memory bank")
    template = re.search(r"^theorem (\w+)0 : piece0\.all (\w+) = true := by decide \+kernel$",
                         source, re.M)
    if template is None:
        raise ValueError(f"Missing clearance proof template for {name}")
    proof, check = template.groups()
    header = source[:template.start()]
    # Check the geometry independently of the contact-matching proof.
    batch_header = header.replace("import HSignalChain", "import HTable")
    namespace = re.search(r"^namespace (\S+)$", header, re.M).group(1)
    # Keep the implication from a verified span to all of its physical trips.
    start = source.index("theorem drawing")
    reduction = source[start:source.index("  rcases hw", start)]
    conclusion = source[source.index("theorem complete"):]
    imports = []
    for i in range(0, pieces, 7):
        module = f"{name}Part{i}"
        imports.append(f"import {module}")
        lines = [batch_header]
        for k in range(i, min(i + 7, pieces)):
            lines.append(f"theorem {proof}{k} : piece{k}.all {check} = true := by decide +kernel")
        lines.append(f"end {namespace}")
        (out / f"{module}.lean").write_text("\n".join(lines) + "\n")
    lines = [*imports, header, reduction.rstrip()]
    for k in range(pieces - 1):
        lines += ["  rcases hw with rfl|hw", f"  · exact {proof}{k}"]
    lines += [f"  rw [hw]; exact {proof}{pieces - 1}", "", conclusion]
    (out / f"{name}.lean").write_text("\n".join(lines))


def generate(rule, out):
    """Write the geometry modules alongside the generated HTable.lean."""
    table = (out / "HTable.lean").read_text()
    numbers = re.findall(r"^def piece(\d+) : List Span :=", table, re.M)
    if not numbers or list(map(int, numbers)) != list(range(len(numbers))):
        raise ValueError("Expected table pieces numbered consecutively from zero")
    host = STRONG / f"Rule{rule}"
    guard = (host / "GateGuard.lean").read_text().replace("1292", "740")
    (out / "GateGuard.lean").write_text(guard)
    aisle = (host / "GateAisle.lean").read_text()
    aisle = aisle.replace("import PortMove", "import PortMove\nimport SerialLoader")
    for field in ("Index", "row", "anchor", "extent"):
        aisle = aisle.replace(f"Loader.{field}", f"SerialLoader.{field}")
    (out / "GateAisle.lean").write_text(aisle)
    port = (COMMON / "PortGuard.lean").read_text().replace("List.finRange 9", "List.finRange 1")
    (out / "PortGuard.lean").write_text(port)
    for name in ("GateDrawing", "GateLoad", "PortDrawing"):
        drawing(out, name, len(numbers))
    # The first input wire of the terminal veto carries the alarm. Both
    # loader inputs and the ordinary memory write now use the same alignment.
    reality = (COMMON / "GateReality.lean").read_text().replace("Fin 10", "Fin 2")
    reality = reality.replace("Loader.separated", "SerialLoader.separated")
    reality = reality.replace("Board.out_halt (a.e q)", "a.s 92 q")
    reality = reality.replace(" (clock : d.W 0 = Echo.Port.clockWrite)", "")
    reality = reality.replace("handoff a d w h clock m", "handoff a d w h m")
    (out / "GateReality.lean").write_text(reality)

    # Only the enclosing fabric changes for the all-tick observer.
    for name in ("Interior", "Patch", "RunBeacon"):
        source = (COMMON / f"{name}.lean").read_text()
        source = source.replace("import GateWorld", "import GateReality")
        source = source.replace("Fin 10", "Fin 2").replace("Loader.row", "SerialLoader.row")
        (out / f"{name}.lean").write_text(source)
