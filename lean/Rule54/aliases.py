"""Check or regenerate the paper's index of the 336 exchange classes."""
import argparse
import base64
import csv
import io

from check_codes import A, D, DUAL, entry, totals
from staggered import HERE, previous


def name(n):
    labels = ('0', '1', '2a', '2o', '3', '4')

    def cases(bits):
        return ''.join(label for i, label in enumerate(labels) if bits >> i & 1)

    return f'B{cases(n)}/S{cases(n >> 6)}'


def map_name(n):
    # Golly's five input bits, most significant first, are N W C E S.
    bits = 0
    for x in range(32):
        index = entry(*(x >> i & 1 for i in (2, 4, 1, 0, 3)))
        bits = 2 * bits + (n >> index & 1)
    return 'MAP' + base64.b64encode(bits.to_bytes(4, 'big')).decode().rstrip('=')


def confined(n):
    # Counts.bounded, written in terms of reachable uniform colours.
    colours = {n & 1, n >> 11 & 1}
    return all((n >> i & 1) == (n >> j & 1)
               for colour, i, j in [(0, 0, 1), (1, 11, 10)] if colour in colours)


def index():
    assert [map_name(n) for n in (453, 461, 1739, 1227)] == [
        'MAPn0wqiA', 'MAPn2xqiA', 'MAP7qvNBg', 'MAP7qnJBg']
    direct = previous()
    with (HERE.parents[1] / 'data/staggered.csv').open() as f:
        direct.extend(int(row['host']) for row in csv.DictReader(f))
    intrinsic = A + [252, 453, 461]
    assert totals(intrinsic + direct + D) == (335, 650)
    rows = {}
    for family, hosts in [('A', intrinsic), ('F', direct), ('G', D), ('Cook', [1121])]:
        for n in hosts:
            m = DUAL[n]
            key = min(n, m)
            assert confined(n) == confined(m)
            status = 'H' if n in (453, 461) else 'excluded' if confined(n) else 'unresolved'
            rows.setdefault(key, (key, n, m, name(n), name(m), map_name(n), map_name(m),
                                  family, status))
    assert len(rows) == 336 and totals(list(rows)) == (336, 652)
    assert totals([n for n in rows if confined(n)]) == (49, 90)
    output = io.StringIO()
    writer = csv.writer(output, lineterminator='\n')
    writer.writerow(['class', 'host', 'exchange', 'name', 'exchange_name', 'map',
                     'exchange_map', 'weak_proof', 'strong_status'])
    writer.writerows(rows[k] for k in sorted(rows))
    return output.getvalue()


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    path = HERE / 'aliases.csv'
    table = index()
    if parser.parse_args().write:
        path.write_text(table)
    else:
        assert path.read_text() == table, 'aliases.csv differs from generated index'
    print('Checked 336 classes and 652 numbered rules')
