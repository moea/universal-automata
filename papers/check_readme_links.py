r"""Check the README links into the census article and its supplement.

Each entry names a link text in README.md or papers/README.md, the PDF it points to and the
label whose page it must carry.  The script compares the #page= value with the page recorded
in the .aux file; with --fix it rewrites the page.  Run it after `make -C papers census`:
    python3 -B papers/check_readme_links.py [--fix]
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LINKS = {
    "README.md": [
        ("guarded readout", "census", "thm:circuit-patterns"),
        ("322 use the marked Rule 54 row and 13 use a column alarm", "census", "tab:overview"),
        ("changing the background", "census", "cor:exterior"),
        ("Planar Appendix F", "supplement", "app:452"),
        ("Census Theorem 5.2", "census", "thm:circuit-patterns"),
        ("Census Theorem 4.7", "census", "thm:tower54"),
        ("Census Theorem 3.3", "census", "thm:F"),
        ("Census Proposition 3.7", "census", "cor:direct-queries"),
        ("Census Theorem S4", "supplement", "thm:direct-transfer"),
        ("Census Proposition S9", "supplement", "prop:2"),
        ("with rectangular blocks and a translation", "census", "thm:general"),
        ("has an encoding", "census", "thm:planar-source"),
        ("Census Theorem 6.15", "census", "thm:general"),
        ("Census Theorem 6.16", "census", "thm:planar-source"),
        ("hide halting", "census", "cor:halting"),
        ("rows that encode inputs", "supplement", "thm:two-encodings"),
        ("Census Corollary 6.8", "census", "cor:halting"),
        ("Census Theorem S16", "supplement", "thm:two-encodings"),
        ("an encoding", "census", "thm:univ-transfer"),
        ("another encoding", "census", "thm:dependence"),
        ("Census Theorem 6.4", "census", "thm:univ-transfer"),
        ("Census Theorem 6.6", "census", "thm:dependence"),
        ("Census Theorem 7.2", "census", "thm:planar-logspace"),
        ("Planar Appendix H", "supplement", "app:limit-proofs"),
    ],
    "papers/README.md": [
        ("each pattern has an encoding that transfers it", "census", "thm:univ-transfer"),
        ("another encoding", "census", "thm:dependence"),
        ("has an encoding", "census", "thm:planar-source"),
        ("hide halting", "census", "cor:halting"),
        ("Theorem 7.2", "census", "thm:planar-logspace"),
        ("Appendix A", "supplement", "sec:clock"),
        ("Appendix B", "supplement", "app:witnesses"),
        ("dependency table", "census", "tab:overview"),
        ("the guards for rule 594", "supplement", "app:452"),
        ("fourteen templates", "supplement", "tab:oneprobe"),
        ("nine-site test for rule 231", "census", "ex:231"),
        ("rule 2142", "census", "ex:2142"),
        ("the cut table", "supplement", "tab:cuts"),
        ("three tests on one plane", "census", "thm:planar-logspace"),
        ("the effect of changing the exterior", "census", "cor:exterior"),
        ("can three sites suffice?", "census", "cor:mixed-size"),
        ("column alarm", "census", "prop:four"),
        ("worked example in 3506", "supplement", "ex:3506"),
        ("target languages", "census", "sec:languages"),
        ("planar Appendix H", "supplement", "app:limit-proofs"),
        ("rule 594", "supplement", "app:452"),
        ("planar Appendix G", "supplement", "app:printing"),
    ],
    "lean/Universal/README.md": [
        ("Section 6 of the census", "census", "sec:alarm"),
    ],
    "data/search/showman/README.md": [
        ("the supplement", "supplement", "thm:two-encodings"),
        ("Corollary 6.8", "census", "cor:halting"),
    ],
    "lean/Computability/README.md": [
        ("Theorem 7.2 of the census", "census", "thm:planar-logspace"),
    ],
    "lean/Rule54/README.md": [
        ("host index", "supplement", "app:witnesses"),
        ("The affine decision lemma", "supplement", "lem:affine"),
        ("worked example with rule 2142", "census", "ex:2142"),
        ("column table", "supplement", "tab:cuts"),
    ],
    "lean/Rule54/Unrestricted.md": [
        ("host index", "supplement", "app:witnesses"),
    ],
    "data/README.md": [
        ("Census Theorem 3.3", "census", "thm:F"),
        ("Census Theorem 4.7", "census", "thm:tower54"),
        ("census Theorem 4.7", "census", "thm:tower54"),
    ],
    "data/search/unrestricted-circuits.md": [
        ("Theorem 4.7", "census", "thm:tower54"),
    ],
}


def labels(doc):
    aux = (ROOT / "papers" / "census" / f"{doc}.aux").read_text()
    return {m[1]: (m[2], int(m[3])) for m in re.finditer(r"\\newlabel\{([^}]+)\}\{\{([^}]*)\}\{(\d+)\}", aux)}


if __name__ == "__main__":
    fix, bad = "--fix" in sys.argv, 0
    lab = {doc: labels(doc) for doc in ("census", "supplement")}
    for name, links in LINKS.items():
        text = (ROOT / name).read_text()
        for words, doc, label in links:
            number, page = lab[doc][label]
            match = re.search(r"\[%s\]\(((?:\.\./)*(?:papers/)?census/%s\.pdf#page=)(\d+)\)" % (re.escape(words), doc), text)
            if not match:
                bad += 1
                print(f"{name}: link [{words}] not found")
                continue
            digits = re.search(r"(Theorem|Corollary|Proposition) (\d+\.\d+|S\d+)$", words)
            if digits and digits[2].removeprefix("S") != number:
                bad += 1
                print(f"{name}: [{words}] should name {digits[1]} {number}")
            if int(match[2]) != page:
                bad += 1
                print(f"{name}: [{words}] has page {match[2]}, should be {page}")
                text = text[:match.start(2)] + str(page) + text[match.end(2):]
        if fix:
            (ROOT / name).write_text(text)
    print("stale README links:", bad)
    sys.exit(1 if bad else 0)
