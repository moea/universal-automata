"""Regenerate codes.json from the five direct certificate families in the rule census.
Run python3 -B visualization/src/transfer/extract.py from the project root.

For each phase store the array of physical columns in one horizontal period.
A row in a column is a truth table indexed by the input triple 4*l + 2*a + r.
The ids match aliases.csv. The browser converts them to Wolfram numbers.
"""
import csv
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
SRC = HERE.parents[2] / 'lean/Rule54'
entries = []


def lean(name):
    return (SRC / (name + '.lean')).read_text()


def add(group, width, ids, *phases):
    assert len(phases) == 2 and len(phases[0]) == len(phases[1])
    assert len(phases[0]) % width == 0
    assert len({len(col) for phase in phases for col in phase}) == 1
    assert all(0 <= row <= 255 for phase in phases for col in phase for row in col)
    entries.append(dict(group=group, g=width, ids=ids, phases=phases))


def table(zero, one):
    return 51 * (zero & 1) + 204 * (one & 1)


def column(h, zero, one):
    return [table(zero >> y, one >> y) for y in range(h)]


for tile, expression in re.findall(r'batch ⟨([0-9,]+)⟩ (.+?)(?: \+\+)?\n', lean('Periodic')):
    h, a, b, c, d = map(int, tile.split(','))
    if expression == '(rules.take 8)':
        ids = json.loads(re.search(r'def rules : List Nat := (.+)', lean('Strip54'))[1])[:8]
    elif expression == '((List.range 4096).filter fun r => r &&& 3595 == 522)':
        ids = [r for r in range(4096) if r & 3595 == 522]
    else:
        ids = json.loads(expression)
    add('Columns', 1, ids, [column(h, a, b)], [column(h, c, d)])

for kind, values, hosts in re.findall(r'batch \((fixed|blink) (\[.+?\])\) (\[.+?\])', lean('Window')):
    a = [17 * v for v in json.loads(values)]
    add('Windows', 1, json.loads(hosts), [a], [[255-v for v in a] if kind == 'blink' else a])
for even, odd, hosts in re.findall(r'batch ⟨(\[.+?\]), (\[.+?\])⟩ (\[.+?\])', lean('Window')):
    add('Windows', 1, json.loads(hosts), [json.loads(even)], [json.loads(odd)])

for tile, hosts in re.findall(r'batch ⟨([0-9,]+)⟩ (\[.+?\])', lean('Pairs')):
    h, a, b, c, d = map(int, tile.split(','))
    cols = [column(h, a, c), column(h, b, d)]
    add('Pairs', 2, json.loads(hosts), cols, cols)

for tile, hosts in re.findall(r'batch ⟨([^⟩]+)⟩\s+(\[[0-9,\s]+\])', lean('StaggeredCodes')):
    data = json.loads('[' + tile + ']')
    if len(data) == 5:
        w, h, _, even, odd = data
        assert len(even) == w and len(even[0]) == h
        add('Staggered', 1, json.loads(hosts), even, odd)
    else:
        rows, _, _ = data
        spacer = [255 * ((row >> 4) & 1) for row in rows]
        a = [table(row, row >> 1) for row in rows]
        b = [table(row >> 2, row >> 3) for row in rows]
        add('Spacers', 2, json.loads(hosts), [a, spacer, b, spacer], [b, spacer, a, spacer])

with (SRC / 'aliases.csv').open() as f:
    direct = {int(row['host']) for row in csv.DictReader(f) if row['weak_proof'] == 'F'}
assert direct == {r for e in entries for r in e['ids']}
assert sum(len(e['ids']) for e in entries) == len(direct) == 296
(HERE / 'codes.json').write_text('[\n' + ',\n'.join(json.dumps(e) for e in entries) + '\n]\n')
