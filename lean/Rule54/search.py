"""All finite-height, one-column, one-step elementary Rule 54
encodings in a dead exterior. Standard Python 3, no dependencies.
"""
from collections import deque
from itertools import product

ROWS = list(product(range(2),repeat=2))  # pixels for source 0, source 1
OUT = (0,0)
TRIPLES = list(product(range(2),repeat=3))

def cell(n,c,u,r,d,l):
    k = u+r+d+l
    if k==2:
        k += int(u==d)   # two opposite neighbours
    elif k>2:
        k += 1
    return n >> (6*c+k) & 1

def valid(n,a,b,c,target):
    for l,m,r in TRIPLES:
        out = (target >> (4*l+2*m+r)) & 1
        if cell(n,b[m],a[m],b[r],c[m],b[l]) != b[out]:
            return False
    return True

def shortest(n,target=54):
    # Each edge validates the middle row, then shifts by one row.
    # Reachability from two exterior rows back to two exterior rows,
    # with one bit recording whether distinct columns were encountered.
    start = (OUT,OUT,False)
    queue = deque([(start,[])])
    seen = {start}
    while queue:
        (a,b,different), path = queue.popleft()
        if a==b==OUT and different:
            return tuple(''.join(str(row[i]) for row in path[:-2]) for i in range(2))
        for c in ROWS:
            v = (b,c,different or c[0]!=c[1])
            if v not in seen and valid(n,a,b,c,target):
                seen.add(v)
                queue.append((v,path+[c]))
    return None

if __name__=='__main__':
    rules = [n for n in range(4096) if (n & 279)==20]
    assert len(rules)==128
    for n in rules:
        cols=shortest(n)
        if cols: print(n,*cols)
