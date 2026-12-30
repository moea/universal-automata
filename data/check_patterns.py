"""Compare the pattern files for the intrinsic hosts, Rule 110 circuits and three rule 81 layouts.

Run with Python 3 from any directory. This checks the literal representations.
The Lean proofs check their dynamics.
"""
from contextlib import redirect_stdout
from io import StringIO
import json
import re
import subprocess
import sys
from pathlib import Path


DATA = Path(__file__).resolve().parent
LEAN = DATA.parent / "lean"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def capture(text, pattern):
    match = re.search(pattern, text, re.MULTILINE)
    require(match, f"Missing Lean declaration matching {pattern}")
    return match[1]


def check_rules(declaration, rules):
    source = (LEAN / "Universal" / "Catalogue.lean").read_text()
    expected = json.loads(capture(source, rf"^def {declaration} : List Nat := (\[.*\])$"))
    require(sorted(rules) == sorted(expected), f"Rule list mismatch for CA.{declaration}")


def compare(rows, width, height, literal, label):
    """Lean puts a one-cell border around the picture. Bit zero is top left."""
    require(len(rows) == height, f"{label} has the wrong height")
    for y, row in enumerate(rows):
        require(len(row) == width and set(row) <= {".", "#"}, f"{label}, invalid row {y}")
    bits = "".join("0" + row + "0" for row in ["." * width] + rows)
    packed = int(bits[::-1].translate(str.maketrans(".#", "01")), 2)
    diff = packed ^ int(literal, 16)
    if diff:
        y, x = divmod((diff & -diff).bit_length() - 1, width + 2)
        raise ValueError(f"{label} differs at row {y - 1}, column {x - 1}")


def check_tiles():
    rules = []
    for path in sorted((DATA / "tiles").glob("tiles_*.json")):
        data = json.loads(path.read_text())
        width = data["W"]
        require(set(data["tiles"]) == {"00", "01", "10", "11"}, f"{path} orientations")
        for rule in data["rules"]:
            rules.append(rule)
            src = (LEAN / "Universal" / "Tiles" / f"T{rule}.lean").read_text()
            for key in ("W", "G"):
                require(int(capture(src, rf"^  {key} := (\d+)$")) == data[key], f"{rule} {key}")
            for key, tile in data["tiles"].items():
                require(key == f"{tile['xodd']}{tile['yodd']}", f"{rule} orientation {key}")
                parity = ", ".join(("false", "true")[int(bit)] for bit in key)
                for kind in ("pass", "gate"):
                    literal = capture(src, rf"^    \| {parity}, \.{kind} => (0x[\da-f]+)$")
                    compare(tile["rest"][kind], width, width, literal, f"{rule} {key} {kind}")
                for axis in ("h", "v"):
                    field = capture(src, rf"^  {axis}m\n((?:    \| .*\n)+)")
                    literal = capture(field, rf"^    \| {parity} => (0x[\da-f]+)$")
                    mask = [["."] * width for _ in range(width)]
                    for y, x in tile[axis]:
                        require(0 <= x < width and 0 <= y < width, f"{rule} {axis} coordinate")
                        mask[y][x] = "#"
                    compare(["".join(row) for row in mask], width, width, literal,
                            f"{rule} {key} {axis} mask")
    check_rules("wireHosts", rules)
    from rule461 import generate
    replay = (DATA / "461.html").read_text()
    match = re.search(r"const layouts=(.*?);", replay, re.DOTALL)
    require(match, "Missing embedded layouts in 461.html")
    layouts = json.loads(match[1])
    for rule in (453, 461):
        path = DATA / "tiles" / f"{rule}.txt"
        require(layouts.get(str(rule)) == list(map(int, path.read_text().split())),
                f"Browser replay differs from {path.name}")
        certificate = StringIO()
        with redirect_stdout(certificate):
            generate(path, rule)
        source = LEAN / "Universal" / "Tiles" / f"T{rule}.lean"
        require(certificate.getvalue() == source.read_text(),
                f"Rule {rule} pictures, readout or seam histories differ")
        rules.append(rule)
    tile_rules = {int(p.stem[1:]) for p in (LEAN / "Universal" / "Tiles").glob("T*.lean")}
    require(sorted(rules) == sorted(tile_rules), "Intrinsic tile files and data differ")
    # The four-phase tiles have their own data type and generator.
    subprocess.run([sys.executable, "-B", str(DATA / "search/rule252/generate.py"), "--check"],
                   check=True)
    rules.append(252)
    print(f"Intrinsic tile checks passed for {len(rules)} rules, both tile kinds and both masks in all four orientations.")


def check_towers():
    data = json.loads((DATA / "rule110.json").read_text())
    # Rule 81 uses its own stripe certificate and has no JSON tower.
    check_rules("rulesD", [81] + [entry["rule"] for entry in data])
    subprocess.run([sys.executable, "-B", str(DATA / "stripe81.py"), "--check-only"],
                   check=True)
    for entry in data:
        rule, w, h = entry["rule"], entry["width"], entry["height"]
        src = (LEAN / "Universal" / "D" / f"R{rule}.lean").read_text()
        shape = capture(src, r"^def shape : Shape := Shape.box (\d+ \d+)$")
        require(shape == f"{w} {h}", f"{rule} shape")
        for key, field in (("G", "steps"), ("s", "shift")):
            require(int(capture(src, rf"^  {key} := (-?\d+)$")) == entry[field], f"{rule} {key}")

        # Move the cut between the repeating block and cap up by the offset.
        offset = 10 if rule == 3208 else 5
        block = entry["block"]
        rest = block[-offset:] + block[:-offset]
        cap0 = block[-offset:] + entry["foot"]
        cap0 += ["." * w] * (h - len(cap0))
        cap1 = cap0.copy()
        for y, x, bit in entry["signal"]:
            row = y + offset - h
            require(0 <= row < h and 0 <= x < w and bit in (0, 1), f"{rule} signal")
            cap1[row] = cap1[row][:x] + ".#"[bit] + cap1[row][x + 1:]
        for name, rows in (("restPic", rest), ("cap0", cap0), ("cap1", cap1)):
            literal = capture(src, rf"^def {name} : Nat := (0x[\da-f]+)$")
            compare(rows, w, h, literal, f"{rule} {name}")
    print(f"Census Theorem 7 patterns passed for {len(data)} JSON towers and the rule 81 stripe.")


if __name__ == "__main__":
    check_tiles()
    check_towers()
