"""Construct the even-even tiles from Rule 252 devices and diagonal routes.

Pictures are sets of physical (x,y) deviations from a periodic background.
Routes use r=(x+y)/2, s=(y-x)/2. The tile centre is the origin.
"""
from functools import cache
from itertools import product

SIDE = 640
PERIOD = 1860
CUT = 176
BACKGROUND = (1, 7, 8, 14)
AXES = {1: (1, 1), -1: (-1, -1), 2: (-1, 1), -2: (1, -1)}


def background(x, y, t):
    return (BACKGROUND[t % 4] >> (x % 2 + 2 * (y % 2))) & 1


def halo(z):
    return {(x + i, y + j) for x, y in z
            for i, j in ((0, 0), (0, 1), (0, -1), (1, 0), (-1, 0))}


def update(z, t, x, y):
    def live(u, v):
        return background(u, v, t) ^ ((u, v) in z)

    neighbours = live(x+1, y) + live(x-1, y) + live(x, y+1) + live(x, y-1)
    return live(x, y) ^ (neighbours >= 2)


def step(z, t):
    return {p for p in halo(z) if update(z, t, *p) != background(*p, t+1)}


def phases(z):
    states = [z]
    for t in range(4):
        states.append(step(states[-1], t))
    assert states.pop() == z
    return states


def advance(diff, idle, t):
    # Only the halo of the difference can deviate from the next idle phase.
    z = idle ^ diff
    return {p for p in halo(diff) if update(z, t, *p) != update(idle, t, *p)}


def join(*pictures):
    z = set().union(*pictures)
    assert len(z) == sum(map(len, pictures))
    return z


def pulse(x, y, i, j, t):
    """Free flight t ticks after the centre crosses (x,y)."""
    assert x % 2 == y % 2 == 0
    cycles, tail = divmod(t, 4)
    x += 2*i*cycles
    y += 2*j*cycles
    z = {(x-i, y), (x, y-j), (x-i, y-j)}
    for u in range(tail):
        z = step(z, u)
    return z


def orient(z, r, s, a, b):
    """Map the r,s axes to signed directions a,b and translate the origin."""
    assert abs(a) != abs(b)
    ax, ay = AXES[a]
    bx, by = AXES[b]
    return {(r-s + (ax*(x+y) + bx*(y-x))//2,
             r+s + (ay*(x+y) + by*(y-x))//2) for x, y in z}


# One elbow and a seven-site absorber. Each elbow adds 24 ticks.
BENDS = phases({(1,-8), (1,0), (1,1), (2,-8), (2,2),
                (3,-2), (3,-1), (4,-7), (4,0), (4,1)})
SINK = {(-2,-8), (-1,-9), (0,-9), (0,-6), (2,-4), (3,-5), (4,-6)}


def wire(*path):
    bends = []
    ticks = 0
    previous = None
    for (r, s), (u, v) in zip(path, path[1:]):
        assert (r == u) != (s == v)
        axis = (1 if u > r else -1) if r != u else (2 if v > s else -2)
        if previous is not None:
            # At an odd physical site the local time is shifted by two.
            assert (2*(r+s)-ticks) % 4 == 0
            bends.append(orient(BENDS[-ticks % 4], r, s, previous, axis))
            ticks += 24
        ticks += 2*(abs(u-r) + abs(v-s))
        previous = axis
    return join(*bends), ticks


def station(r, s, a, b, discard=True):
    arm = {(-2,-1), (-2,0), (-1,1), (-1,2), (0,-2),
           (1,-1), (1,0), (9,0), (10,2), (10,3)}
    other = {(-16-x, 24-y) for x, y in arm}
    sink = {(38+x, -30+y) for x, y in SINK} if discard else set()
    return orient({(x+8, y-12) for x, y in join(arm, other, sink)}, r, s, a, b)


@cache
def junction(p, q, discard=True):
    """Replay one timing pair from the intrinsic universality article, including the unused exit."""
    if abs(p-q) <= 28:
        left, right = q-56, p-56
    else:
        assert abs(p-q) >= 72
        left, right = p, q
    # In this orientation the two arms are half-turns about (-8,12).
    base = station(2, 10, 1, 2, discard)
    start = min(p, q) - 48
    stop = 148 + max(left, right) + 64
    assert start % 4 == stop % 4 == 0
    z = join(base, pulse(14, 12, -1, -1, start-p),
             pulse(-30, 12, 1, 1, start-q))
    for t in range(start, stop):
        z = step(z, t)
    end = join(base, pulse(-28, 34, -1, 1, stop-148-right))
    if not discard:
        end = join(end, pulse(12, -10, 1, -1, stop-148-left))
    assert z == end, (p, q, discard)
    return left, right


def check_logic():
    """Check both exits, then replay the stations that absorb their first exit."""
    pairs = set()

    def station_pair(p, q, discard=True):
        pairs.add((p, q))
        result = junction(p, q, False)
        if discard:
            assert junction(p, q) == result
        return result

    for a, b in product(range(2), repeat=2):
        u = station_pair(-128*a, 28-56*b)[1]
        v = station_pair(u, 44)[1]
        south, east = station_pair(v, -28, False)
        g = a and not b
        assert (south, east) == (44-128*g, -28-56*g)
        assert station_pair(-72, -56*b)[1] == -128*b
    assert len(pairs) == 11
    assert {abs(p-q) for p, q in pairs} == {0, 16, 28, 72, 100, 156}


# The three clock returns each take exactly PERIOD ticks. Straight segments
# can cross when the pulses arrive at different times.
RETURNS = [
    [(4,-14), (4,24), (-28,24), (-28,56), (-38,56), (-38,24), (-48,24),
     (-48,34), (-22,34), (-22,44), (-48,44), (-48,66), (-58,66), (-58,-48),
     (-48,-48), (-48,-6), (-22,-6), (-22,4), (-48,4), (-48,14), (-38,14),
     (-38,-38), (-28,-38), (-28,14), (6,14)],
    [(2,14), (2,-26), (22,-26), (22,-63), (32,-63), (32,-26), (42,-26),
     (42,-62), (52,-62), (52,-26), (62,-26), (62,-62), (72,-62), (72,-26),
     (82,-26), (82,-36), (16,-36), (16,-46), (82,-46), (82,-73), (92,-73),
     (92,-18), (-4,-18)],
    [(5,3), (-12,3), (-12,-8), (92,-8), (92,49), (82,49), (82,23),
     (16,23), (16,13), (82,13), (82,3), (72,3), (72,38), (62,38),
     (62,3), (52,3), (52,38), (42,38), (42,3), (32,3), (32,39),
     (22,39), (22,3), (5,3)],
]


@cache
def clock():
    """Return the idle picture and one period of deviations from it."""
    core = {(-9,18), (-9,19), (-8,20), (-7,16), (-7,17), (-6,18), (-6,19),
            (-2,0), (0,-1), (0,0), (1,-1), (2,-3), (2,-2), (16,-17),
            (16,-16), (17,-15), (17,-14), (18,-18), (19,-17), (19,-16)}
    routes = [wire(*path) for path in RETURNS]
    assert all(t == PERIOD for _, t in routes)
    idle = phases(join(core, *(z for z, _ in routes)))
    start = {(15,21), (-21,7), (-20,7), (26,-9), (15,20), (27,-9),
             (27,-10), (-21,8), (14,21)}
    diff = start
    orbit = {}
    for t in range(-24, PERIOD-24):
        if t == 112:
            emitted = pulse(14, -12, -1, 1, t)
            assert emitted <= diff
            diff = diff - emitted
        orbit[t % PERIOD] = diff
        diff = advance(diff, idle[t % 4], t)
    assert diff == start
    return idle[0], orbit


def hardware(kind):
    fixtures = [station(-128, 8, 2, 1)]
    active = []

    def route(*points):
        z, ticks = wire(*points)
        fixtures.append(z)
        return ticks

    def source(epoch, r, s, a, b):
        idle, orbit = clock()
        assert epoch % 4 == 0
        z = orbit[(-epoch) % PERIOD]
        if epoch < 0:
            # The pass clock has already emitted the current pulse.
            z = join(z, pulse(14, -12, -1, 1, -epoch))
        fixtures.append(orient(idle, r, s, a, b))
        active.append(orient(z, r, s, a, b))

    north = 92 + route((-160,-160), (-160,-64), (-117,-64), (-117,-3))
    assert north == 540
    if kind == 'gate':
        fixtures += [station(-70, -2, -1, -2), station(103, 5, -1, -2, False)]
        first = 164 + route((-160,160), (-139,160), (-139,19))
        assert first + 28 == north
        second = first + 148 + route((-107,9), (-81,9))
        third = second + 148 + route((-71,-23), (-71,-40), (-36,-40), (-36,16), (92,16))
        east = route((102,-16), (102,-160), (160,-160))
        south = route((104,26), (104,58), (160,58), (160,160))
        assert third + 148 - 28 + east == PERIOD + 92
        assert third + 148 + 44 + south == PERIOD + 164
        delay1 = route((-11,-149), (-11,-13), (-59,-13))
        delay2 = route((-11,149), (-11,40), (163,40), (163,-6), (114,-6))
        source(second + 44 - delay1, -12, -136, 1, 2)
        source(third - 28 - delay2, -12, 136, 1, -2)
    else:
        assert kind == 'pass'
        fixtures.append(orient(SINK, -133, 163, 2, -1))
        delay1 = route((13,147), (-139,147), (-139,19))
        delay2 = route((-13,-145), (98,-145), (98,-160), (160,-160))
        south = route((-107,9), (-76,9), (-76,-32), (-36,-32), (-36,10),
                      (24,10), (24,-32), (160,-32), (160,160))
        assert north + 148 + south == PERIOD + 164
        source(north - 72 - delay1, 0, 146, 2, -1)
        source(PERIOD + 92 - delay2, 0, -146, 2, 1)

    return phases(join(*fixtures)), join(*active)


def arrival(main, bit):
    return 164 - 128*bit if main else 92 - 56*bit


def output(main, bit):
    anchor = (0, 320, -1, 1) if main else (320, 0, 1, 1)
    return pulse(*anchor, -arrival(main, bit))


def build(kind):
    """Restoring clock phase and all four pictures at the common cut."""
    idle, active = hardware(kind)
    cuts = {}
    for a, b in product(range(2), repeat=2):
        diff = join(active, pulse(-320, 0, 1, 1, -arrival(True, a)),
                    pulse(0, -320, -1, 1, -arrival(False, b)))
        for t in range(PERIOD):
            if t == CUT:
                cuts[a, b] = diff ^ idle[0]
            diff = advance(diff, idle[t % 4], t)
        gate = a and not b
        east, south = (gate, gate) if kind == 'gate' else (0, b)
        assert diff == join(active, output(False, east), output(True, south))
    return active ^ idle[0], cuts
