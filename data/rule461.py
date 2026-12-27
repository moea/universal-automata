"""Write the Lean data for Rules 453 and 461 from sparse resting pictures."""
from itertools import product
from pathlib import Path
import argparse

H={(0,1),(1,0),(1,2),(2,1),(2,3),(3,2),(3,4)}

def rotate(p):
    return {(-y,x) for x,y in p}

def step(p,t,rule=461):
    """Deviations from the uniform plane, dead on even ticks."""
    def at(x,y):
        return int((x,y) in p) ^ (t%2)
    out=set()
    for x,y in {(x+i,y+j) for x,y in p for i,j in [(0,0),(0,1),(1,0),(0,-1),(-1,0)]}:
        h=at(x-1,y)+at(x+1,y)
        v=at(x,y-1)+at(x,y+1)
        k=6*at(x,y)+(0,1,2 if h==v else 3,4,5)[h+v]
        if ((rule>>k)&1)==t%2:
            out.add((x,y))
    return out


def rotated(p,k):
    for _ in range(k):
        p=rotate(p)
    return p

def generate(path, rule=None):
    """Keep the original default for custom files. Infer 453 from 453.txt."""
    if rule is None:
        rule = 453 if Path(path).name == "453.txt" else 461
    if rule not in (453, 461):
        raise ValueError("expected rule 453 or 461")
    tokens=iter(map(int,Path(path).read_text().split()))
    m,g=next(tokens),next(tokens)
    def read():
        n=next(tokens)
        cells={(next(tokens),next(tokens)) for _ in range(n)}
        if len(cells)!=n or any(max(abs(x),abs(y))>=m for x,y in cells):
            raise ValueError("duplicate cell or coordinate outside the tile")
        return cells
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
                q=step(q,t,rule)
            assert all(r=='[]' for r in data[52:])
            films[axis].append(f'    | {ij} => ['+', '.join(data[:52])+']')
    print(f'''import Universal.BlinkTiles

/-! Rule {rule}. Generated from data/tiles/{rule}.txt. Coordinates index the framed square. -/
namespace CA.R{rule}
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
    print(f'''
def filmAt (mask : Nat) (data : List (List Nat)) (s : Bool) (t : Nat) : Nat :=
  (if t % 2 == 0 then 0 else mask) ^^^ (if s && t < 52 then bits (data.getD t []) else 0)

def film : Film where
  V := fun i j => filmAt tiles.box.vmask (cols i j)
  U := fun i j => filmAt tiles.box.umask (rows i j)

def test := BlinkTiles.run tiles film (Rule.ofNat {rule})

end CA.R{rule}''')

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path, nargs="?", help="sparse tile file")
    parser.add_argument("--rule", type=int, choices=(453, 461),
                        help="defaults to 453 for 453.txt, otherwise 461")
    args = parser.parse_args()
    generate(args.path or Path(__file__).parent / "tiles" / f"{args.rule or 461}.txt", args.rule)
