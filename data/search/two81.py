"""Finite verification for a two-addition variant of the rule 81 stripe.

Run with Python 3.10+ from anywhere in this checkout. See lean/Universal/Stripe81/Two.lean for
the induction to infinite space and time. Uses just the original layout
from data/stripe81.py. X and Y are in Naszvadi's original orientation.
"""
from itertools import product
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
base = run_path(str(Path(__file__).resolve().parents[1] / "stripe81.py"))["base"]
assert sum(map(len,base.values())) == 78
points = {(x, y) for y, xs in base.items() for x in xs}
points.update([(30,22), (49,20)])
assert len(points) == 80

# Symbols in increasing source order. 2 denotes a pulse arriving four ticks late.
def legal(word):
    return all(a == 1 or b != 2 for a,b in zip(word, word[1:]))

def output(l,m,r):
    if (m == 1) ^ (l == 1 or r == 1):
        return 1
    return 2 if (l,m,r) in [(0,1,1), (2,1,1), (2,0,0)] else 0

# Each row is an integer, with bits 1..128 representing X=4..131 in
# a block and X=-124..3 in a cap. Y=-16..47. Bit 0 and bit 129 are ghosts.
inner = (1<<129)-2

def trail(t, arrival, x):
    if t < arrival:
        return 0
    return 1<<x if t == arrival or t%2 == 0 else 7<<(x-1)

def port(t, a, right, y):
    # At a join, right=0 denotes X=3, right=1 denotes X=4 (mod 128).
    v = (t%2) ^ int(t%2 and not right and y in (12,13))
    if a:
        v ^= (trail(t, 1+2*right+4*(a==2), 19) >> (y+16)) & 1
    return v

def side(t, r, m, lower):
    # Seam at Y=-17,-16. lower=1 is Y=-16. At the opposite edge
    # use the same function with (m,l) and Y=47,48.
    v = (t%2)*inner
    if m:
        v ^= trail(t, 67-2*lower+4*(m==2), 20-3)
    if r != m:
        v ^= trail(t, 183+2*lower+4*(1 not in (r,m)), 59-3)
    return v

def evolve(c,w,e,n,s):
    three = ((w^e)&n&s) | ((n^s)&w&e)
    return (~(w|e|n|s) | (~c & three)) & inner

def start(kind, m):
    if kind == "block":
        cells = {((x-4)%128+1,y) for x,y in points}
    else:
        cells = {(x+125,y) for x,y in points if x<4}
        cells.update((x+125,y) for x in [0,1] for y in [2,3,4])
        if m:
            cells.add((127,3))
    return [sum(1<<x for x,h in cells if h==y) for y in range(-16,48)]

def verify(kind, triple):
    l,m,r = triple
    block = kind == "block"
    b = output(l,m,r)
    rows = start(kind,m)
    for t in range(535):
        if t == 528:
            saved = rows
        if t == 534:
            assert saved == rows, (kind,triple,"cycle")
        if t == 4 and block:
            assert ((rows[19]>>1)&1) == (m==1)
        if block:
            top, first = [side(t,r,m,k) for k in (0,1)]
            last, bottom = [side(t,m,l,k) for k in (0,1)]
        else:
            top = first = last = bottom = (t%2)*inner
        assert (rows[0],rows[-1]) == (first,last), (kind,triple,t,"side")
        framed = [top]
        for i,c in enumerate(rows):
            y=i-16
            if block:
                west, left = [port(t,m,k,y) for k in (0,1)]
                right, east = [port(t-516,b,k,y) for k in (0,1)]
            else:
                west = left = t%2
                right, east = [port(t,m,k,y) for k in (0,1)]
            assert (c>>1&1,c>>128&1)==(left,right), (kind,triple,t,"port",y)
            framed.append(c | west | (east<<129))
        framed.append(bottom)
        rows = [evolve(c,c<<1,c>>1,n,s)
                for n,c,s in zip(framed,framed[1:],framed[2:])]
        if t==1 and block and triple==(0,0,0):
            assert rows==start(kind,m), "idle two-cycle"

def main():
    for c,w,e,n,s in product(range(2),repeat=5):
        count=w+e+n+s
        assert (evolve(2*c,2*w,2*e,2*n,2*s)>>1)&1 == (count==0 or count==3 and not c)
    triples = [v for v in product(range(3), repeat=3) if legal(v)]
    for v in product(range(3), repeat=4):
        if legal(v):
            assert legal([output(*v[:3]),output(*v[1:])]),v
    for v in triples:
        index=sum(int(x==1)<<k for k,x in enumerate(reversed(v)))
        assert (output(*v)==1)==(54>>index&1)
        verify("block",v)
    for m in (0,1):
        verify("cap",(0,m,0))
    print(f"Passed {len(triples)} triples, two caps, all seams, readout, closure and recurrence.")

if __name__=="__main__":
    main()
