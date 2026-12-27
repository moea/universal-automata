"""Rule 461 on the plane. Discrepancies from the alternating background.
Coordinates increase east and south. Each port is a set of (x, y) pairs.
All tests use the 12-bit rule directly, independently of the C++ search.
"""
from itertools import product
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError('Please enable assertions.')


def move(z, x, y):
    return {(u+x, v+y) for u, v in z}


def rotate(z):
    return {(-y, x) for x, y in z}


H = {(0,1),(1,0),(1,2),(2,1),(2,3),(3,2),(3,4)}
YH = {(x,-y) for x,y in H}
TH = {(y,x) for x,y in H}
RH = {(y,-x) for x,y in H}

# (oscillator, NW input, SW input, output at t=48).
VETO = (
    {(-1,-1),(1,-1),(-2,0),(0,0),(2,0),(-1,1),(1,1)},
    move(TH, -13, -15), move(RH, -13, 7), move(RH, 11, -17)
)
AND33 = (
    {(-1,-5),(1,-5),(-2,-4),(0,-4),(2,-4),(-3,-3),(-1,-3),(1,-3),(3,-3),
     (-4,-2),(-2,-2),(0,-2),(2,-2),(4,-2),(-3,-1),(-1,-1),(1,-1),(3,-1),
     (-2,0),(0,0),(2,0),(-1,1),(1,1),(-3,2),(-1,2),(-4,3),(-2,3),(0,3),
     (-3,4),(-1,4),(-2,5),(0,5),(-1,6)},
    move(H, -12, -6), move(YH, -12, 11), move(H, 10, 19)
)
AND32 = (
    {(2,-5),(1,-4),(3,-4),(0,-3),(2,-3),(4,-3),(-1,-2),(1,-2),(3,-2),
     (0,-1),(2,-1),(4,-1),(-1,0),(1,0),(3,0),(-1,1),(1,1),(2,1),
     (-2,2),(0,2),(2,2),(-3,3),(-1,3),(1,3),(-2,4),(0,4),(2,4),
     (-3,5),(-1,5),(1,5),(-2,6),(0,6)},
    move(H, -13, -12), move(YH, -13, 11), move(YH, 9, -14)
)


def step(z, t):
    bg = t % 2
    assert (461 >> (11*bg)) & 1 == 1-bg
    # Outside this finite halo all five neighbours take uniform values.
    halo = z | move(z, -1, 0) | move(z, 1, 0) | move(z, 0, -1) | move(z, 0, 1)

    def live(x, y):
        return bg ^ ((x,y) in z)

    result = set()
    for x, y in halo:
        h = live(x-1, y)+live(x+1, y)
        v = live(x, y-1)+live(x, y+1)
        k = [0, 1, 2 if h == v else 3, 4, 5][h+v]
        if (461 >> (6*live(x,y)+k)) & 1 == bg:
            result.add((x,y))
    return result


def run(z, duration):
    for t in range(duration):
        z = step(z, t)
    return z


def free(z, velocity, t):
    dx, dy = velocity
    q, r = divmod(t, 2)
    return move(run(z, r), q*dx, q*dy)


def gap(a, b, k=0):
    return min(p[k] for p in b)-max(p[k] for p in a)


SE, NE, SW = (1,1), (1,-1), (-1,1)


def check(name, rest, inputs, out, direction, table, duration, middle=None):
    # Each input has its own independently chosen bit in each slot.
    assert run(rest, 4) == rest and duration % 4 == 0
    assert len(inputs) in (2, 3) and (len(inputs) == 2 or direction == SE)
    paths = list(zip(inputs, [SE, NE, SW]))
    for z, v in paths + [(out, direction)]:
        assert run(z, 2) == move(z, *v)
    def packet(t, bits):
        return set().union(*(free(p, v, t) for (p,v), bit in zip(paths,bits) if bit))

    distances = []
    for bits in product((0,1), repeat=len(paths)):
        state = rest | packet(0, bits)
        assert run(rest | packet(-24, bits), 24) == state
        for t in range(duration+1):
            if middle is not None and t == 48:
                assert state == middle(*bits)
            # Later A and B are left of the active region. Later C, when
            # present, is to its right. Each further slot increases each
            # gap by duration/2. The nearest previous output is to the
            # right of the current packet, or below it in the cascade.
            later = [free(z, v, t-duration) for z,v in paths]
            left = later[0] | later[1]
            old = free(out, direction, t)
            distances.extend([gap(left,state), gap(left,old),
                              gap(move(old, duration//-2, 0),old)])
            # Later A and B move to the right and diverge backwards in y.
            distances.extend([gap(later[0],later[1],1),
                              gap(move(left,duration//-2,0),left)])
            if len(paths) == 3:
                right = later[2]
                distances.extend([gap(state,right), gap(state,old,1),
                                  gap(right,old,1), gap(left,right),
                                  gap(right,move(right,duration//2,0))])
            else:
                distances.append(gap(state,old))
            if t < duration:
                state = step(state, t)
        target = rest | (out if table(*bits) else set())
        assert state == target, (name, bits)
    # Directly replay every ordered pair of slot inputs. This checks
    # concatenation separately from the general separation argument.
    words = list(product((0,1), repeat=len(paths)))
    for first, second in product(words, repeat=2):
        initial, final = rest.copy(), rest.copy()
        for k, bits in enumerate((first, second)):
            initial |= packet(-k*duration, bits)
            if table(*bits):
                final |= free(out, direction, (1-k)*duration)
        assert run(initial, 2*duration) == final, (name, first, second)
    print(name, duration, 'ticks, minimum gap', min(distances))
    assert min(distances) > 2


def cascade():
    c,a,b,o = AND33
    d,v,w,r = (move(rotate(q), 17,32) for q in VETO)
    assert w == o
    assert v == move({(-x,y) for x,y in H}, 32,19)
    assert r == move(H,34,43)
    z = move(v,24,-24)
    rest = c | d

    def middle(i,j,k):
        return rest | (o if i and j else set()) | (v if k else set())

    check('AND then veto', rest, [a,b,z], r, SE, lambda i,j,k: i and j and not k, 96, middle)


def match_log(path):
    expected = {(3,7): VETO, (4,32): AND32, (4,33): AND33}
    for line in Path(path).read_text().splitlines():
        if not line.startswith('gate '):
            continue
        fields = line.split()
        key = int(fields[1]), int(fields[3])
        if key in expected:
            parts = {}
            for token in fields[10:]:
                if ',' in token:
                    parts[tag].add(tuple(map(int, token.split(','))))
                else:
                    tag = token
                    parts[tag] = set()
            assert tuple(parts[tag] for tag in 'CABO') == expected.pop(key)
    assert not expected, expected.keys()
    print('All three witnesses match the search output')


if __name__ == '__main__':
    if len(sys.argv) == 2:
        match_log(sys.argv[1])
    for name, data, direction, table in [
        ('veto', VETO, NE, lambda a,b: b and not a),
        ('AND32', AND32, NE, lambda a,b: a and b),
        ('AND33', AND33, SE, lambda a,b: a and b),
    ]:
        rest,a,b,out = data
        check(name, rest, [a,b], out, direction, table, 48)
        # Two negative controls. Removing the catalyst spoils at least
        # one unary case. Advancing B by two ticks spoils the joint case.
        assert run(a, 48)
        assert run(rest | a | free(b,NE,2), 48) != (rest | (out if table(1,1) else set()))
    cascade()
