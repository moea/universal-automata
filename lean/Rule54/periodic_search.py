"""Search periodic column codes using the local rule in search.py."""
from collections import Counter, deque
from itertools import product
from search import TRIPLES, cell

def exchange(n):
    def flip(j):
        return (6 if j < 6 else 0) + (5, 4, 2, 3, 1, 0)[j % 6]
    return sum((1 - (n >> flip(j) & 1)) << j for j in range(12))

def key(n):
    return min(n, exchange(n))

def find(n, period):
    # A row that distinguishes the bits next tick also distinguishes them
    # now, because the output must depend on the two horizontal neighbours.
    # Around a time cycle this forces row sensitivity to be constant.
    rows = [tuple((p,p^d) for p in phases) for d in (0,1)
            for phases in product((0,1), repeat=period)]
    def works(a,b,c):
        return all(cell(n,b[i][m],a[i][m],b[i][r],c[i][m],b[i][l])
                   == b[(i+1)%period][m^(l|r)]
                   for i in range(period) for l,m,r in TRIPLES)
    edges = {(a,b):[c for c in rows if works(a,b,c)]
             for a,b in product(rows, repeat=2)}
    # Seek a vertical cycle containing at least one sensitive row.
    for a,b in edges:
        if b[0][0] == b[0][1]:
            continue
        queue = deque([(a,b,[])])
        seen = {(a,b)}
        while queue:
            u,v,path = queue.popleft()
            for z in edges[u,v]:
                if (v,z) == (a,b):
                    return tuple(''.join(str(row[i][bit]) for row in path+[v])
                                 for i in range(period) for bit in (0,1))
                if (v,z) not in seen:
                    seen.add((v,z))
                    queue.append((v,z,path+[v]))

if __name__ == '__main__':
    hits = {}
    for n in range(4096):
        if n != key(n):
            continue
        code = find(n,1) or find(n,2)
        if code:
            hits[n] = code
    strips = [2708,2716,2740,2748,2772,2780,2804,2812,3164]
    extra = [r for r in range(4096) if r & 3595 == 522]
    extra += [2709,2741,2773,2805,157,189,221,253,931]
    assert set(hits) == set(map(key, strips + extra))
    print(len(hits), 'exchange classes')
    print(Counter(hits.values()))
