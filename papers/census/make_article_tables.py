r"""Write the data tables of the article and of the supplement.

census-circuit-table.tex  parameters and guards of the 26 circuit rules, from
                          lean/Rule54/Circuits/towers.json and data/check_circuit_occurrence.py
census-dir-table.tex      the 296 rules of Dir with the subsets Dir_0, Dir_1 and Dir_b, from the
                          directory in census-directory.tex and rule_sets.json
census-stripe-table.tex   the 81 sites of the component for rule 131, from data/stripe81.py
census-lean-table.tex     rule numbers in Lean and layouts of the 26 circuits, from towers.json
census-module.tex         module and cap of rule 1696 by lines, from towers.json

Usage:  python3 papers/census/make_article_tables.py [--check]
With --check nothing is written; the script fails if a file on disk differs.
"""
import json
import re
import sys
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
TEX = ROOT / "papers" / "census"
WEIGHTS = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048]
PAIR = {1: 2048, 2048: 1, 4: 1024, 1024: 4, 64: 512, 512: 64, 8: 32, 32: 8, 128: 16, 16: 128, 256: 2, 2: 256}


def exchange(rule):
    """Pairs (B0,S4), (B1,S3), (B2a,S2a), (B2o,S2o), (B3,S1), (B4,S0); outputs are complemented."""
    return sum(PAIR[w] for w in WEIGHTS if not rule & w)


def sep(n):
    """A quantity with a thin LaTeX comma between thousands."""
    return f"{n:,}".replace(",", "{,}")


# Local time from which the seams are constant, as found when the seam histories were generated.
T0 = {131: 528, 594: 1480, 1082: 1512, 1618: 1709, 1650: 1250, 1696: 1138, 1698: 1157, 1704: 1147, 1706: 1161,
      3088: 1289, 3090: 1286, 3096: 1793, 3098: 1726, 3120: 1509, 3122: 1508, 3128: 1440, 3130: 1650, 3216: 1260,
      3218: 1257, 3344: 1259, 3346: 1256, 3352: 1793, 3354: 1726, 3376: 1509, 3378: 1508, 3472: 1260}
# Rules whose modules have XOR junctions.
XOR = {594, 3088, 3090, 3216, 3218, 3344, 3346, 3472}


def circuits():
    sys.path.insert(0, str(ROOT / "papers"))
    from wolfram import from_lean
    check = run_path(str(ROOT / "data" / "check_circuit_occurrence.py"))
    data = json.loads((ROOT / "lean/Rule54/Circuits/towers.json").read_text())
    stripe = check["Stripe"]
    par = {from_lean(c["rule"]): (c["width"], c["height"], c["steps"], c["delay"], c["px"], int(c["zero"]))
           for c in data["circuits"]}
    par[from_lean(stripe.rule)] = (64, 128, stripe.g, stripe.delay, stripe.px, int(stripe.zero))
    guards = {from_lean(n): [(x, y) for x, y, state in sites if state]
              for n, sites in check["GUARDS"].items()}
    assert set(par) == set(guards) == set(T0) and len(par) == 26
    groups = {}
    for r in sorted(par):
        groups.setdefault((par[r], T0[r], tuple(guards[r]), r in XOR), []).append(r)
    rows = []
    for ((w, h, g, d, p, chi), t0, sites, xor), rules in groups.items():
        name = ", ".join(map(str, rules)) + ("\\rlap{$^\\dagger$}" if xor else "")
        rows.append(" & ".join([name, f"${w}\\times{h}$", sep(g), str(d), str(p), str(chi), sep(t0),
                                ", ".join(f"$({x},{y})$" for x, y in sites)]) + "\\\\")
    return "\n".join([
        "% Written by papers/census/make_article_tables.py.",
        "\\begin{tabular}{@{}l@{\\quad}crrrcrl@{}}", "\\toprule",
        "Rules & $W\\times H$ & $G$ & $d$ & $p$ & $\\chi$ & $T_0$ & Live guards\\\\\\midrule",
        *rows, "\\bottomrule", "\\end{tabular}", ""])


def direct():
    tex = (TEX / "census-directory.tex").read_text()
    entries = re.findall(r"\\host([abcd])\{(\d+)(?:/(\d+))?\}", tex)
    for kind, first, second in entries:
        assert exchange(int(first)) == int(second or first), first
    rules = sorted(int(a) for k, a, _ in entries if k in "db")
    band = {int(a) for k, a, _ in entries if k == "b"}
    sets = json.loads((HERE / "rule_sets.json").read_text())
    fam = sets["families"]
    two = set(sets["two_columns"])
    one = {r for rs in fam.values() for r in rs}
    zero = set(fam["copy"]) | set(fam["390"]) | set(fam["212"])
    assert len(rules) == 296 and len(band) == 43 and len(one) == 236 and len(zero) == 88 and len(two) == 33
    assert one <= set(rules) and two <= set(rules) and not two & one - {604}
    assert len({min(r, exchange(r)) for r in rules}) == 296
    assert sorted(fam["copy"]) == sorted(44 + sum(w for i, w in enumerate([2, 16, 64, 128, 256, 512]) if n >> i & 1)
                                         for n in range(64))

    def show(group):
        def mark(r):
            sup = ("*" if r in band else "") + ("\\dagger" if r in two else "")
            return f"{r}$^{{{sup}}}$" if sup else str(r)
        return ", ".join(mark(r) for r in sorted(group))

    parts = [
        ("$\\mathsf{Dir}_0$", "the 64 rules of~\\eqref{eq:family54} and " + show(zero - set(fam["copy"]))),
        ("$\\mathsf{Dir}_1\\setminus\\mathsf{Dir}_0$", show(one - zero)),
        ("$\\mathsf{Dir}\\setminus\\mathsf{Dir}_1$", show(set(rules) - one)),
    ]
    counts = (len(zero), len(one - zero), len(set(rules) - one))
    lines = ["% Written by papers/census/make_article_tables.py from census-directory.tex",
             "% and papers/census/rule_sets.json.",
             "\\begin{tabular}{@{}p{\\textwidth}@{}}", "\\toprule"]
    for n, ((name, members), count) in enumerate(zip(parts, counts)):
        lines.append(f"{name} ({count} rules): {members}\\\\" + ("\\addlinespace" if n < 2 else ""))
    lines += ["\\bottomrule", "\\end{tabular}", ""]
    return "\n".join(lines)


def stripe():
    """The component of rule 131, listed by Y'."""
    data = run_path(str(ROOT / "data" / "stripe81.py"))
    cells = {(x, y) for y, xs in data["base"].items() for x in xs}
    added = {(x, y) for y, xs in data["additions"].items() for x in xs}
    assert len(cells) == 78 and len(added) == 3 and not cells & added
    cells |= added
    entries = []
    for y in sorted({y for _, y in cells}):
        xs = ", ".join(f"({x})" if (x, y) in added else str(x) for x in sorted(x for x, v in cells if v == y))
        entries.append(f"\\textbf{{{y}:}}~{xs}")
    return "% Written by papers/census/make_article_tables.py from data/stripe81.py.\n" + ";\n".join(entries) + ".%\n"


def lean_numbers():
    sys.path.insert(0, str(ROOT / "papers"))
    from wolfram import from_lean
    data = json.loads((ROOT / "lean/Rule54/Circuits/towers.json").read_text())
    entries = sorted([(from_lean(c["rule"]), c["rule"], str(c["layout"])) for c in data["circuits"]] + [(131, 81, "---")])
    assert from_lean(81) == 131 and len(entries) == 26 and {e[2] for e in entries} == set(data["layouts"]) | {"---"}
    lines = ["% Written by papers/census/make_article_tables.py from towers.json.",
             "\\begin{tabular}{@{}l*{13}{r}@{}}", "\\toprule"]
    for n, part in enumerate((entries[:13], entries[13:])):
        for name, k in (("Rule", 0), ("In Lean", 1), ("Entry", 2)):
            lines.append(" & ".join([name, *(str(e[k]) for e in part)]) + "\\\\" +
                         ("\\midrule" if k == 2 and n == 0 else ""))
    return "\n".join([*lines, "\\bottomrule", "\\end{tabular}", ""])


def runs(line):
    """The maximal runs of live cells of a line of towers.json."""
    out, x = [], 0
    for count, cell in re.findall(r"(\d*)([.#])", line):
        n = int(count or 1)
        if cell == "#":
            if out and out[-1][1] == x - 1:
                out[-1][1] = x + n - 1
            else:
                out.append([x, x + n - 1])
        x += n
    return out


def module():
    sys.path.insert(0, str(ROOT / "papers"))
    from wolfram import from_lean
    data = json.loads((ROOT / "lean/Rule54/Circuits/towers.json").read_text())
    circuit, = [c for c in data["circuits"] if from_lean(c["rule"]) == 1696]
    layout = data["layouts"][str(circuit["layout"])]
    w, h = circuit["width"], circuit["height"]
    assert (w, h) == (306, 391) and circuit["signal"] == [[395, 8, 0]] and len(layout["block"]) == h

    def show(rows, height):
        rows = [runs(row) for row in rows] + [[]] * (height - len(rows))
        entries, start = [], 0
        for y in range(1, height + 1):
            if y == height or rows[y] != rows[start]:
                name = str(start) if y == start + 1 else f"{start}--{y - 1}"
                cells = ", ".join(str(a) if a == b else f"{a}--{b}" for a, b in rows[start]) or "none"
                entries.append(f"\\textbf{{{name}:}}~{cells}")
                start = y
        live = sum(b - a + 1 for row in rows for a, b in row)
        assert all(0 <= a <= b < w for row in rows for a, b in row)
        return ";\n".join(entries) + ".", live

    block, live = show(layout["block"], h)
    foot, low = show(layout["foot"], h)
    return "\n".join([
        "% Written by papers/census/make_article_tables.py from towers.json.",
        f"\\emph{{Module ({sep(live)} live cells).}} {block}", "",
        f"\\emph{{Cap for the bit zero ({sep(low)} live cells).}} {foot}", ""])


if __name__ == "__main__":
    bad = 0
    for name, text in (("census-circuit-table.tex", circuits()), ("census-dir-table.tex", direct()),
                       ("census-stripe-table.tex", stripe()), ("census-lean-table.tex", lean_numbers()),
                       ("census-module.tex", module())):
        path = TEX / name
        if "--check" in sys.argv:
            if not path.exists() or path.read_text() != text:
                bad += 1
                print(name, "is out of date")
        else:
            path.write_text(text)
    print("article tables:", "stale %d" % bad if "--check" in sys.argv else "written")
    sys.exit(1 if bad else 0)
