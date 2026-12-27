"""Write the Lean data for Rule 461 from sparse resting pictures."""
from itertools import product
from pathlib import Path
import sys

H={(0,1),(1,0),(1,2),(2,1),(2,3),(3,2),(3,4)}

def rotate(p):
    return {(-y,x) for x,y in p}

def step(p,t):
    """Deviations from the uniform plane, dead on even ticks."""
    def at(x,y):
        return int((x,y) in p) ^ (t%2)
    out=set()
    for x,y in {(x+i,y+j) for x,y in p for i,j in [(0,0),(0,1),(1,0),(0,-1),(-1,0)]}:
        h=at(x-1,y)+at(x+1,y)
        v=at(x,y-1)+at(x,y+1)
        k=6*at(x,y)+(0,1,2 if h==v else 3,4,5)[h+v]
        if ((461>>k)&1)==t%2:
            out.add((x,y))
    return out


def rotated(p,k):
    for _ in range(k):
        p=rotate(p)
    return p

def generate(path):
    tokens=iter(map(int,Path(path).read_text().split()))
    m,g=next(tokens),next(tokens)
    def read():
        return {(next(tokens),next(tokens)) for _ in range(next(tokens))}
    gate,ps=read(),read()
    assert list(tokens)==[]
    w=2*m
    def pixels(cells):
        return '['+','.join(str((y+m+1)*(w+2)+x+m+1) for x,y in sorted(cells))+']'
    rest=[]
    hm,vm,marks=[],[],[]
    films=[[],[]]
    ports=[{(-m-16+y,16-x) for x,y in H}, {(-16+y,-m-16+x) for x,y in H},
           {(m-16+x,16-y) for x,y in H}, {(-16+x,m-16+y) for x,y in H}]
    for i,j in product(range(2),repeat=2):
        k=((0,3),(1,2))[j][i]
        ij=str(bool(i)).lower()+', '+str(bool(j)).lower()
        for kind,c in [('gate',gate),('pass',ps)]:
            rest.append(f'    | {ij}, .{kind} => bits '+pixels(rotated(c,k)))
        p=[rotated(q,k) for q in ports]
        h,v=p[2:]
        if k%2:
            h,v=v,h
        hm.append(f'    | {ij} => bits '+pixels(h))
        vm.append(f'    | {ij} => bits '+pixels(v))
        for n,c in enumerate((h,v,rotated(gate-ps,k))):
            x,y=min(c)
            marks.append(f'    | {ij}, '+(str(n) if n<2 else '_')+f' => ({x+m},{y+m})')
        for axis in (0,1):
            data=[]
            q=min(p,key=lambda z:min(a[axis] for a in z))
            for t in range(64):
                strip={a for a in q if a[axis] in (-m-1,-m)}
                data.append(pixels(strip))
                q=step(q,t)
            assert all(r=='[]' for r in data[52:])
            films[axis].append(f'    | {ij} => ['+', '.join(data[:52])+']')
    print('''import Universal.BlinkTiles

/-! Rule 461. Generated from data/tiles/461.txt. Coordinates index the framed square. -/
namespace CA.R461
open BlinkTiles
set_option maxRecDepth 20000
set_option maxHeartbeats 0

def bits (xs : List Nat) := xs.foldl (fun z x => z ||| (1 <<< x)) (0 : Nat)

def tiles : TileSet where''')
    print(f'  W := {w}\n  G := {g}')
    for name,fields in [('rest',rest),('hm',hm),('vm',vm),('mark',marks)]:
        print('  '+name)
        print(*fields,sep='\n')
    print('''  name := fun _ _ b => if b then .gate else .pass
  V0 := fun _ _ => 0
  U0 := fun _ _ => 0
  V1 := fun _ _ => []
  U1 := fun _ _ => []''')
    for name,entries in zip(['cols','rows'],films):
        print(f'\ndef {name} : Bool → Bool → List (List Nat)')
        print(*entries,sep='\n')
    print('''
def filmAt (mask : Nat) (data : List (List Nat)) (s : Bool) (t : Nat) : Nat :=
  (if t % 2 == 0 then 0 else mask) ^^^ (if s && t < 52 then bits (data.getD t []) else 0)

def film : Film where
  V := fun i j => filmAt tiles.box.vmask (cols i j)
  U := fun i j => filmAt tiles.box.umask (rows i j)

def test := BlinkTiles.run tiles film (Rule.ofNat 461)

end CA.R461''')

if __name__=='__main__':
    generate(sys.argv[1] if len(sys.argv)>1 else Path(__file__).parent/"tiles"/"461.txt")
