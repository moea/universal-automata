"""Reconstruct Rule 54 tower certificates in the specified output directory.

In towers.json each layout is named by its first host. A number before '.' or
'#' repeats that cell, and trailing dead cells are omitted. The rows of the
block come first, then the rows of its end cap (foot). Each signal entry gives
[row, column, bit] in that combined picture for the cap encoding input one.
The generated towers use drift -1. Rule 81 has a separate proof with zero drift.
The compiler and simulator only suggest certificates, which are checked by
Lean's kernel for all eight local inputs.
"""
import argparse
from collections import defaultdict
import json
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def unpack(row, width):
    if not re.fullmatch(r"(?:[0-9]*[.#])*", row):
        raise ValueError(f"Invalid tile row {row!r}")
    cells = "".join(cell * int(count or 1) for count, cell in re.findall(r"([0-9]*)([.#])", row))
    if len(cells) > width:
        raise ValueError(f"Tile row exceeds width {width}")
    return cells.ljust(width, ".")


def circuits():
    data = json.loads((HERE / "towers.json").read_text())
    catalogue = (HERE.parents[1] / "Universal" / "Catalogue.lean").read_text()
    rules = re.search(r"def rulesD : List Nat := (\[[^\]]*\])", catalogue)
    generated = [c["rule"] for c in data["circuits"]]
    if not rules or json.loads(rules[1]) != [81, *generated]:
        raise ValueError("Circuit hosts differ from rulesD")
    for c in data["circuits"]:
        w, h = c["width"], c["height"]
        layout = data["layouts"][str(c["layout"])]
        for key in ("block", "foot"):
            c[key] = [unpack(row, w) for row in layout[key]]
        if not (0 < len(c["foot"]) <= h == len(c["block"])):
            raise ValueError(f"Invalid block dimensions for host {c['rule']}")
        for y, x, bit in c["signal"]:
            if not (h <= y < h + len(c["foot"]) and 0 <= x < w and bit in (0, 1)):
                raise ValueError(f"Invalid input signal for host {c['rule']}")
        yield c


def films(simulator, c):
    """Reconstruct a film from each seam's bit changes, then check locality."""
    g = c["steps"]
    spec = f"{c['rule']} {c['width']} {c['height']} {g} {len(c['foot'])} {len(c['signal'])}\n"
    spec += "".join(f"{y} {x} {bit}\n" for y, x, bit in c["signal"])
    spec += "\n".join(c["block"] + c["foot"]) + "\n"
    raw = subprocess.check_output([simulator], input=spec, text=True)
    changes = defaultdict(lambda: defaultdict(dict))
    settled = {}
    for line in raw.splitlines():
        mask, time, seam, *event = line.split()
        if seam == "L":
            settled[int(mask)] = int(time)
        else:
            index, value = map(int, event)
            changes[int(mask), seam][int(time)][index] = value
    if len(settled) != 8 or max(settled.values()) >= 2 * g:
        raise ValueError(f"Missing or unsettled case for host {c['rule']}")

    def read(mask, seam):
        events = changes[mask, seam]
        events.setdefault(0, {})
        path = []
        bits = 0
        for t, frame in sorted(events.items()):
            for index, value in frame.items():
                if value:
                    bits |= 1 << index
                else:
                    bits &= ~(1 << index)
            if not path or path[-1][1] != bits:
                path.append((t, bits))
        return path

    # Physical columns 0, 1, 2 are the logical right, centre and left inputs.
    # V (block side) may see two inputs. C (cap side) and D (bottom) see one.
    paths = {"V": {}, "C": {}, "D": {}}
    limit = max(settled.values())
    for mask in range(8):
        inputs = f"{mask:03b}"[::-1]
        for seam, key in (("V", inputs[:2]), ("C", inputs[0]), ("D", inputs[0])):
            path = read(mask, seam)
            if paths[seam].setdefault(key, path) != path:
                raise ValueError(f"Nonlocal seam {seam} on host {c['rule']}")
            # The upper seam uses the bottom film delayed by one generation.
            limit = max(limit, path[-1][0] + 1 + (g if seam == "D" else 0))
    for mask in range(8):
        upper = read(mask, "U")
        result = str((54 >> mask) & 1)
        shifted = {max(0, t - g): value for t, value in upper}
        if any(0 < t < g for t, _ in upper) or list(shifted.items()) != paths["D"][result]:
            raise ValueError(f"Incorrect upper seam on host {c['rule']} for mask {mask}")
    return paths, limit


def pack(rows, width):
    """Shape.box stores one padding cell on each side of the picture."""
    return hex(sum(1 << ((y + 1) * (width + 2) + x + 1)
                   for y, row in enumerate(rows) for x, cell in enumerate(row) if cell == "#"))


def film(path):
    value = f"(.still {hex(path[-1][1])})"
    for (_, bits), (time, _) in reversed(list(zip(path, path[1:]))):
        value = f"(.cut {time} (.still {hex(bits)}) {value})"
    return value


def decision(values, prefix=""):
    """Branch on the named input bits, merging identical subtrees."""
    if prefix in values:
        return f"(.is {values[prefix]})"
    left = decision(values, prefix + "0")
    right = decision(values, prefix + "1")
    return left if left == right else f"(.ask {len(prefix)} 0 {left} {right})"


def cases(rule, name, test):
    rows = "(rowsOver tower.first tower.K)"
    check = f"tower.{test} (Rule.ofNat {rule})"
    return "\n".join([
        *(f"theorem {name}_{i} : {check} ({rows}.getD {i} fun _ => 0) = true := by decide +kernel"
          for i in range(8)),
        f"theorem {name} : {rows}.all ({check}) = true := all_of_getD _ _ fun i h => match i, h with",
        *(f"  | {i}, _ => {name}_{i}" for i in range(8)),
        "  | n + 8, h => absurd (show n + 8 < 8 from h) (by omega)",
    ])


def certificate(c, paths, limit):
    r, w, h, g = c["rule"], c["width"], c["height"], c["steps"]
    d, px, v = c["delay"], c["px"], str(c["zero"]).lower()
    foot = [list(row) for row in c["foot"]]
    for y, x, bit in c["signal"]:
        foot[y - h][x] = ".#"[bit]
    code = f"""/- A physical Rule 54 certificate for host {r}. Generated by Circuits/generate.py. -/
import Climb54
namespace CA.Circuit{r}

def shape : Shape := Shape.box {w} {h}
"""
    options = {}
    for seam, alternatives in paths.items():
        names = {}
        values = {}
        for key, path in sorted(alternatives.items()):
            movie = film(path)
            if movie not in names:
                names[movie] = seam.lower() + str(len(names))
                code += f"def {names[movie]} : Film := {movie}\n"
            values[key] = names[movie]
        options[seam] = decision(values)
    truth = decision({f"{i:03b}": str((54 >> i) & 1) for i in range(8)})
    return code + f"""def restPic : Nat := {pack(c['block'], w)}
def cap0 : Nat := {pack(c['foot'], w)}
def cap1 : Nat := {pack(foot, w)}

def tower : Tower where
  b := shape
  rest := restPic
  cap := fun u => if u then cap1 else cap0
  V := {options['V']}
  D := {options['D']}
  C := {options['C']}
  N := {truth}
  G := {g}
  L := {limit}
  first := [0, 1]
  later := [0, 1]
  K := [0, 1, 2]
  d := {d}
  px := {px}
  v := {v}
  s := -1
set_option Elab.async false
theorem near : tower.near = true := by decide +kernel
{cases(r, "caps", "capOk")}
{cases(r, "blocks", "block54Ok")}

theorem runs : RunsRule54With (Rule.ofNat {r}) {w} {h} {g} {d} (-1) {px} {v} :=
  runs54_of_tower _ tower (by decide) (Shape.box_ok _ _ (by decide) (by decide)) near caps blocks blocks
#print axioms runs
end CA.Circuit{r}
"""


def generate(output):
    output.mkdir(parents=True, exist_ok=True)
    files = []
    with tempfile.TemporaryDirectory() as tmp:
        simulator = Path(tmp) / "films"
        subprocess.run(["c++", "-std=c++17", "-O3", HERE / "films.cpp", "-o", simulator], check=True)
        for c in circuits():
            paths, limit = films(simulator, c)
            path = output / f"R{c['rule']}.lean"
            path.write_text(certificate(c, paths, limit))
            files.append(path)
            print(c["rule"], c["width"], c["height"], c["steps"], c["delay"], c["px"],
                  int(c["zero"]), limit, flush=True)
    return files


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    generate(parser.parse_args().output)
