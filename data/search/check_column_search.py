"""Rerun the searches for direct encodings and compare them with the 296 rules of Dir.

Usage:  python3 -B data/search/check_column_search.py [processes]

column_codes.cpp decides which classes have a direct encoding with one column
per site, one host step per generation and at most two column types. The
other three programs search families of a restricted form with four column
types or with two columns per site. Needs a C++ compiler, about one minute
of processor time.
"""
import itertools
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / "papers"), str(ROOT / "data/search"), str(ROOT / "papers/census")]
from wolfram import from_lean  # noqa: E402
import period4  # noqa: E402
from make_article_tables import exchange  # noqa: E402


def smaller(rules):
    return {min(r, exchange(r)) for r in rules}


def direct():
    text = (ROOT / "papers/census/census-directory.tex").read_text()
    return {int(n) for n in re.findall(r"\\host[bd]\{(\d+)", text)}


def main(processes=1):
    table = smaller(direct())
    assert len(table) == 296
    with tempfile.TemporaryDirectory() as out:
        def build(path):
            exe = Path(out) / Path(path).stem
            subprocess.run(["c++", "-O3", "-std=c++17", str(ROOT / path), "-o", str(exe)], check=True)
            return exe

        def run(job):
            exe, *args = job
            done = subprocess.run([str(exe), *map(str, args)], check=True, capture_output=True, text=True)
            assert "closed walks exist" not in done.stderr
            return [int(line.split()[0]) for line in done.stdout.splitlines()]

        one = build("data/search/column_codes.cpp")
        cuts = [0, 300, 600, 900, 1300, 1800, 2400, 3200, 4096]
        jobs = [(one, a, b) for a, b in zip(cuts, cuts[1:])]
        jobs += [(build("lean/Rule54/pairs.cpp"),), (build("data/search/two_ticks.cpp"),)]
        with ThreadPoolExecutor(processes) as pool:
            *parts, pairs, spacers = pool.map(run, jobs)
    two_types = smaller(itertools.chain(*parts))
    four_types = smaller(from_lean(n) for mode in (0, 1) for n, _ in period4.search(mode))
    two_columns = smaller(map(from_lean, pairs + spacers))
    print("one column, at most two types:", len(two_types))
    print("one column, four types, further classes:", sorted(four_types - two_types))
    print("two columns, further classes:", len(two_columns - two_types - four_types))
    assert two_types <= table and four_types <= table and two_columns <= table
    assert two_types | four_types | two_columns == table
    assert (len(two_types), len(four_types - two_types), len(two_columns - two_types - four_types)) == (258, 6, 32)
    print("together the 296 classes of Dir")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
