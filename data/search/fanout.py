"""A physically reusable H to two H fork in Rule 461.
Positions are discrepancies from the alternating background.
Coordinates are (east, south), and t=0 is a dead background.
"""
from functools import cache
from pathlib import Path
import sys

if __package__:
    from .gates import H, TH, SE, SW, VETO, move, rotate, step, run, free, gap
else:
    from gates import H, TH, SE, SW, VETO, move, rotate, step, run, free, gap

if not __debug__:
    raise RuntimeError('Run with assertions enabled.')

C = {
    (-5,-8),(-6,-7),(-4,-7),(-5,-6),(-3,-6),(0,-6),(2,-6),(-6,-5),
    (-4,-5),(-2,-5),(-1,-5),(1,-5),(3,-5),(-5,-4),(-3,-4),(-2,-4),
    (0,-4),(2,-4),(4,-4),(-4,-3),(-1,-3),(1,-3),(3,-3),(5,-3),
    (-2,-2),(0,-2),(2,-2),(4,-2),(6,-2),(-2,-1),(-1,-1),(1,-1),
    (3,-1),(5,-1),(6,-1),(7,-1),(-3,0),(-1,0),(1,0),(2,0),
    (4,0),(5,0),(6,0),(7,0),(-2,1),(0,1),(2,1),(4,1),
    (6,1),(-3,2),(-1,2),(1,2),(3,2),(5,2),(7,2),(-4,3),
    (-2,3),(0,3),(2,3),(4,3),(6,3),(-3,4),(-1,4),(1,4),
    (3,4),(5,4),(-2,5),(0,5),(2,5),(4,5),(-1,6),(1,6),
    (3,6),(0,7),(2,7),(1,8),
}
D = {(0,3),(1,2),(1,4),(2,1),(2,3),(3,0),(3,2),(3,4),(4,1),(4,3)}
XH = {(-x,y) for x,y in H}
J = {(i,i+1) for i in range(5)} | {(i+1,i) for i in range(5)} | {(5,6)}
K = {(0,1),(1,0),(1,2),(2,1),(3,2)}

# H arrives from the northwest. The two output positions below are at t=168.
REST = C | move(D,-29,-29) | move(rotate(D),-33,27)
INPUT = move(H,-46,-39)
LEFT = move(XH,-41,-8)
RIGHT = move(TH,-22,39)


def outputs(t):
    return free(LEFT,SW,t-168) | free(RIGHT,SE,t-168)


def slot(duration):
    assert duration % 4 == 0 and duration >= 168
    low = 1000
    for active in (False,True):
        current = REST | (INPUT if active else set())
        for t in range(duration+1):
            later = free(INPUT,SE,t-duration)
            earlier = outputs(t+duration)
            low = min(low,gap(later,current,1),gap(current,earlier,1),
                      gap(free(INPUT,SE,t-2*duration),later,1),
                      gap(earlier,outputs(t+2*duration),1))
            if t < duration:
                current = step(current,t)
        assert current == (REST | outputs(duration) if active else REST)
    return low



# Bringing the two D oscillators closer shortens both branches.
SMALL = C | move(D,-15,-15) | move(rotate(D),-13,7)
SMALL_INPUT = move(H,-10,-3)
SMALL_LEFT = move(XH,-13,-8)
SMALL_RIGHT = move(TH,-10,11)
ADAPTER = SMALL | move(VETO[0],-9,14)


def halo(z):
    return z | move(z,-1,0) | move(z,1,0) | move(z,0,-1) | move(z,0,1)


def check(name, rest, source, duration, left, right=None):
    exits = [(left, SW)]
    if right is not None:
        exits.append((right, SE))

    def outgoing(t):
        return set().union(*(free(p,v,t-duration) for p,v in exits))

    assert duration % 4 == 0 and run(rest,4) == rest
    for z,v in [(source, SE)] + exits:
        assert run(z,2) == move(z,*v)

    # Before -128 and after duration+128, growing vertical gaps separate
    # all rays from the oscillator. The two exits also separate in x.
    quiet = [run(rest,t) for t in range(4)]
    for t in range(4):
        assert gap(free(source,SE,t-128),quiet[t],1) > 2
        assert gap(quiet[t],outgoing(duration+128+t),1) > 2
        if right:
            assert gap(free(left,SW,128+t),free(right,SE,128+t)) > 2

    film = []
    state = rest | free(source,SE,-128)
    for t in range(-128,duration+129):
        if t <= 0:
            assert state == quiet[t%4] | free(source,SE,t), (name,t)
        if t >= duration:
            assert state == quiet[t%4] | outgoing(t), (name,t)
        if 0 <= t <= duration:
            film.append(state ^ quiet[t%4])
        state = step(state,t)

    @cache
    def difference(t):
        if t < 0:
            return free(source,SE,t)
        if t > duration:
            return outgoing(t)
        return film[t]

    @cache
    def region(t):
        return halo(difference(t))

    # Check every relative displacement divisible by four through 512.
    # For a pair touching the finite film this is direct halo disjointness.
    # If both lie on free rays, the closest points for each parity suffice.
    # More separation increases y gaps on the same ray. The two exits
    # diverge in x, so trajectories on distinct exit rays never overlap.
    for t in (0,1):
        if right:
            assert gap(free(left,SW,t+1),free(right,SE,t+5)) > 2
            assert gap(free(left,SW,t+5),free(right,SE,t+1)) > 2
        # On the incoming and outgoing rays all particles travel south
        # by one cell every two ticks. At delay 512 check both parities.
        assert gap(difference(t-2),difference(t-2+512),1) > 2

    def separated(delay):
        return (all(region(t).isdisjoint(region(t+delay))
                    and region(t).isdisjoint(region(t-delay)) for t in range(duration+1))
                and all(region(t).isdisjoint(region(t+delay))
                        for t in range(duration-delay+1,0))
                and all(gap(difference(t-delay),difference(t),1)>2 for t in (-2,-1))
                and all(gap(free(z,v,t),free(z,v,t+delay),1)>2
                        for t in (1,2) for z,v in exits))

    threshold = 4 + max([0]+[n for n in range(4,513,4) if not separated(n)])
    # Delays beyond 512 only widen these vertical bounds.
    for t in range(duration+1):
        assert gap(difference(t-512),film[t],1)>2
        assert gap(film[t],difference(t+512),1)>2
    assert threshold <= 512
    # A direct replay at the closest guaranteed spacing catches errors
    # in the port convention independently of the discrepancy argument.
    start = rest | source | free(source,SE,-threshold)
    end = rest | outgoing(duration) | outgoing(duration+threshold)
    assert run(start,duration+threshold) == end
    print(name, duration, 'ticks, stream spacing from', threshold, 'in multiples of 4')
    return threshold


def discovery(log=None):
    # A direct, unsteered collision gives two distinct outgoing particles.
    # Repetition fails until the five-cell return path is redirected.
    source = move(H,-18,-11)
    j = move(rotate(J),-18,13)
    k = move({(-x,-y) for x,y in K},-15,-12)
    if log is not None:
        target = 'kind 0 mask 10 error 0 '
        line = next(row for row in Path(log).read_text().splitlines() if target in row)
        parsed = {}
        for token in line.split()[line.split().index('C'):]:
            if ',' in token:
                parsed[tag].add(tuple(map(int,token.split(','))))
            else:
                tag = token
                parsed[tag] = set()
        assert parsed == {'C':C, 'A':source, 'X':C | j | k}
        print('Oscillator, input and two outputs match the evolutionary search')
    assert run(C,4)==C and run(C | source,56)==C | j | k
    assert run(j,2)==move(j,-1,1) and run(k,2)==move(k,-1,-1)
    assert run(C | source | move(source,-28,-28),112) != (
        C | j | k | move(j,-28,28) | move(k,-28,-28))
    print('Unsteered fork reset once and failed the two-input control')


if __name__ == '__main__':
    discovery(sys.argv[1] if len(sys.argv)==2 else None)
    assert slot(256) == 3
    assert check('Fork', REST, INPUT, 168, LEFT, RIGHT) == 124
    assert check('Compact fork', SMALL, SMALL_INPUT, 40, SMALL_LEFT, SMALL_RIGHT) == 68
    assert check('Parity adapter', ADAPTER, SMALL_INPUT, 40, SMALL_LEFT) == 68
