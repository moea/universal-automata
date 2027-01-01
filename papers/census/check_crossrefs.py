r"""Check the hard-coded references between the article and its supplement.

census.tex declares each target in the supplement as \suppdef{label}{kind}{number}{page};
supplement.tex declares each target in the article as \maindef{label}{kind}{number}{page}.
The script compares every declaration with the number and page recorded for that label in
the other document's .aux file.  With --fix it rewrites the stale declarations.  It also
reports labels that are cited with \supp, \suppn, \main or \mainn but never declared.

Usage (after `make -C papers census`):  python3 papers/census/check_crossrefs.py [--fix]
Repeat build and --fix until the script reports no stale declaration.
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2] / "papers" / "census"


def labels(doc):
    aux = (ROOT / f"{doc}.aux").read_text()
    return {m[1]: (m[2], int(m[3])) for m in re.finditer(r"\\newlabel\{([^}]+)\}\{\{([^}]*)\}\{(\d+)\}", aux)}


def printed(label, number, macro):
    if label.startswith("eq:"):
        return f"({number})"
    if macro == "maindef":
        return number
    return ("S." if number[0].isalpha() else "S") + number


def check(source, macro, target, fix):
    text = (ROOT / f"{source}.tex").read_text()
    lab = labels(target)
    stale = 0

    def repl(m):
        nonlocal stale
        label, kind, number, page = m[1], m[2], m[3], int(m[4])
        want, real = printed(label, lab[label][0], macro), lab[label][1]
        if (want, real) != (number, page):
            stale += 1
            print(f"{source}.tex: {label}: {kind} {number} p.{page} should be {kind} {want} p.{real}")
        return f"\\{macro}{{{label}}}{{{kind}}}{{{want}}}{{{real}}}"

    new = re.sub(r"\\%s\{([^}]+)\}\{([^}]*)\}\{([^}]+)\}\{(\d+)\}" % macro, repl, text)
    if fix and new != text:
        (ROOT / f"{source}.tex").write_text(new)
    declared = set(re.findall(r"\\%s\{([^}]+)\}" % macro, text))
    use = "suppn?" if macro == "suppdef" else "mainn?"
    files = sorted(ROOT.glob("*.tex")) + sorted((ROOT / "figures").glob("*.tex"))
    used = set()
    for path in files:
        used |= set(re.findall(r"\\%s\{([^}]+)\}" % use, path.read_text()))
    return stale, used - declared, declared - used


if __name__ == "__main__":
    fix = "--fix" in sys.argv
    s1, m1, u1 = check("census", "suppdef", "supplement", fix)
    s2, m2, u2 = check("supplement", "maindef", "census", fix)
    print("stale declarations:", s1 + s2, "| undeclared targets:", sorted(m1 | m2),
          "| unused declarations:", sorted(u1 | u2))
    sys.exit(1 if (s1 + s2 or m1 or m2) else 0)
