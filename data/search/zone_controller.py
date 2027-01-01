"""A finite controller with quadratic slot count, run against the exact echo law.

This is an experiment at the level of slots. It is not a statement about the
cellular automaton: no register circuit or installation exists for it.

A later variant of this controller is verified in Lean at the same level,
lean/Strong/Common/ZoneTheorem.lean (`CA.Echo.Zone.zone_controller`). The
verified variant differs in three places. Its first zone is J0 = 4*a0+1 >= 33
with delay 2^(2*a0+9), where this program takes J0 and the delay as arguments.
It compares the stop echo with the herald slot, this program with the marker
slot. Its interpreter samples once per period until it is restarted, this
program stops reading at the first invalid letter.

Model. Slot q carries a write bit W(q) and may be queried. A query at q returns
the parity of the number of earlier writes h with q-h a power of two (every
power, including 1, 2, 4, ...). Two writes are never a power of two apart and no
write slot is queried: the program checks both, which is the hypothesis
`AllowedGap` of lean/Strong/Common/Epoch.lean under which the reply law is
proved for rules 595 and 603.

The controller below is a finite automaton: its state is a mode, a few flags,
counters bounded by constants, the interpreter state and scanned bit, J mod 12,
and a shift register of five bits. It never stores a time, a delay or a length.
(The Python object also carries `J` and slot numbers; they are used only to
address the simulated echo stream and in assertions.)

Design.
* Slots repeat with period 384 = 128*3. All writes are in slots divisible by
  three. A write in slot h returns at h+2^a in the same residue modulo 128 once
  2^a >= 128, and in residue 1 or 2 modulo three according to the parity of a.
* One clock pulse at slot 0 returns at every power of two. After clock echo
  2^J the controller is active in a zone inside [2^J, 2^(J+1)).
* Inside a zone each generation of the tape word is read at one delay D, a
  power of two with odd exponent, and rewritten c slots later. Generations
  alternate between two channels. A generation starts when the echo at delay 2D
  of the previous marker is followed c slots later by the echo at delay D of
  the current marker (the herald).
* The zone ends at the first echo, of the right parity, of a pulse written at
  the clock echo. The controller then marks two later generations with park
  pulses and falls idle. After the next clock echo the first park echoes of the
  right parity replay the parked word. Their spacing fixes the next delay: the
  same D, or 4D in every fourth zone.
"""
import sys, bisect

FRAME, CHN = 384, 128
LAG = 1600                      # c: four frames and a change of channel
PARITY_RULE = True              # take park echoes of one parity only (a control switches this off)

def cls(ch, sub):
    for k in range(3):
        r = (ch + CHN*k) % FRAME
        if r % 3 == sub % 3:
            return r
    raise AssertionError

CLOCK, TIME = 0, 3
PARK = {'A': 6, 'B': 6+64}
MARK = lambda g, x: 9+3*g + (64 if x == 'B' else 0)
DATA = lambda g, x: 18+3*g + (64 if x == 'B' else 0)
OTHER = {'A': 'B', 'B': 'A'}

def next_in_class(t, r):
    """First slot >= t with residue r modulo FRAME."""
    return t + (r - t) % FRAME


class Line:
    """The write history and the exact echo."""
    def __init__(self):
        self.writes = set()
        self.by_channel = {}
        self.queried = set()
        self.last_write = -10**9
    def write(self, q):
        assert q % 3 == 0, 'write outside the write phase'
        assert q not in self.queried, 'write in a queried slot'
        a = 1
        while a <= q:
            assert q - a not in self.writes, ('two writes a power of two apart', q, a)
            a *= 2
        assert q not in self.writes
        self.writes.add(q)
        self.by_channel.setdefault(q % CHN, []).append(q)
        self.last_write = max(self.last_write, q)
    def echo(self, q):
        assert q not in self.writes, 'query in a write slot'
        self.queried.add(q)
        e, a = 0, 1
        while a <= q:
            if q - a in self.writes:
                e ^= 1
            a *= 2
        return e
    def next_arrival(self, t, ch, subs):
        """First slot >= t in channel ch, phase in subs, with echo one.

        An echo at delay 128 or more stays in the channel of its write, so it
        is found from the writes of that channel. An echo at a smaller delay
        comes from a write at most 64 slots earlier, so the slots up to 64
        after the last write are examined one by one."""
        best = None
        for q in range(t, self.last_write + 65):
            if q % CHN == ch and q % 3 in subs and self.echo_peek(q):
                best = q
                break
        for h in self.by_channel.get(ch, ()):
            a = CHN
            while True:
                q = h + a
                if best is not None and q >= best:
                    break
                if q >= t and q % 3 in subs and self.echo_peek(q):
                    best = q
                    break
                a *= 2
        return best
    def echo_peek(self, q):
        e, a = 0, 1
        while a <= q:
            if q - a in self.writes:
                e ^= 1
            a *= 2
        return e


class Halt(Exception):
    pass


class Controller:
    def __init__(self, line, delta, J0, trace=None):
        self.line, self.delta = line, delta
        # The start enables the controller shortly before clock echo 2^J0, after
        # the loader has finished, and sets its register J mod 12. The
        # controller itself never knows J.
        self.J = J0 - 1
        self.enabled = 2**J0 - FRAME
        self.state, self.bit = 0, None
        self.moves = 0
        self.trace = trace
        self.rows = []
        self.log = []

    # ---- one generation: read a word bit by bit, write the next one -------
    def transduce(self, first_read, read_class_step, first_write, write_marker, park):
        """Read bits at first_read + FRAME*i. Write the marker and the new
        word. Every write of bit i comes after the read of bit i+4."""
        line = self.line
        move = self.delta.get((self.state, self.bit))
        if move is None:
            raise Halt(first_read)
        w, d, nxt = move
        line.write(write_marker)
        if park is not None:
            line.write(park)
        bits, letters, out = [], [], []
        ended = None               # index of the first invalid letter
        f = 0
        def letter(j):
            if ended is not None and j >= ended:
                return (0, 0)
            return letters[j]
        while True:
            # read input bit f
            if ended is None:
                b = line.echo(first_read + FRAME*f)
                bits.append(b)
                if f % 3 == 0 and b == 0:
                    ended = f // 3
                if f % 3 == 2:
                    letters.append((bits[f-1], bits[f]))
            # write output bit g = f-4
            g = f - 4
            if g >= 0:
                j, k = divmod(g, 3)
                assert ended is None or True
                if ended is not None and j >= ended + 2:
                    break
                # letter j of the output: its validity bit needs no lookahead
                if k == 0:
                    bitv = 1
                else:
                    if ended is not None and j == ended + 1:
                        L, R = 0, 0
                    else:
                        carry_in = w if j == 0 else (letter(j-1)[0] if d == 'R' else letter(j-1)[1])
                        x = letter(j+1)
                        L, R = (carry_in, x[1]) if d == 'R' else (x[0], carry_in)
                    bitv = (1, L, R)[k]
                    if k == 2:
                        out.append((L, R))
                if bitv:
                    line.write(first_write + FRAME*g)
            f += 1
        x0 = letters[0] if letters else (0, 0)
        self.bit = x0[1] if d == 'R' else x0[0]
        self.state = nxt
        self.moves += 1
        self.rows.append(out)
        if self.trace is not None:
            want = self.trace(self.moves)
            assert (self.state, self.bit, out) == want, ('frame', self.moves, (self.state, self.bit, out), want)
        return first_write + FRAME*(3*len(out))      # end of the new word

    # ---- a zone ----------------------------------------------------------
    def run(self, zones):
        line = self.line
        t, active = self.enabled, 0
        while active < zones:
            # wait for the clock echo
            q = line.next_arrival(t, CLOCK, (1, 2))
            self.J += 1
            J = self.J
            assert q == 2**J, (q, J)
            par = (J-1) % 2                       # parity of the delay that replays the park
            sub = 1 if par == 0 else 2
            line.write(next_in_class(q+1, cls(TIME, 0)))
            quad = (J % 4 == 1)                   # this zone uses four times the previous delay
            g_old, g = (J-1) % 3, J % 3
            x1 = 'A' if quad else 'B'
            clock_next = 2**(J+1)
            watch = (sub,) if PARITY_RULE else (1, 2)
            t1 = line.next_arrival(q+1, PARK[x1], watch)
            if t1 is None or t1 >= clock_next:
                t = q+1                           # nothing parked: wait for the next clock echo
                continue
            t2 = line.next_arrival(t1+1, PARK['A'], watch)
            assert t2 is not None and t2 < clock_next
            active += 1
            # the dummy marker M and the first generation
            read0 = next_in_class(t2+1, cls(DATA(g_old, 'A'), sub))
            write0 = next_in_class(read0 + 4*FRAME, cls(DATA(g, 'A'), 0))
            m0 = write0 - (cls(DATA(g, 'A'), 0) - cls(MARK(g, 'A'), 0)) % FRAME
            y = m0 - t2
            xlag = y + (3*LAG if quad else 0)
            line.write(t1 + xlag)
            assert (t1 + xlag) % FRAME == cls(MARK(g, 'B'), 0)
            D = (m0 - (t1 + xlag)) - LAG          # used in assertions only
            assert D & (D-1) == 0 and D.bit_length() % 2 == 0, D
            # the stop signal: first echo of this parity of the pulse written at the clock
            stop_at = line.next_arrival(t2+1, TIME, (sub,))
            assert stop_at is not None and stop_at < clock_next, (stop_at, clock_next)
            end = self.transduce(read0, None, write0, m0, None)
            cur, gens, stage, count = 'A', 1, 0, 0
            quad_next = ((J+1) % 4 == 1)
            last = m0
            self.log.append(dict(J=J, start=t2, D=D, stop=stop_at))
            while True:
                # herald: echo at delay 2D in the other channel, then c later at delay D in this one
                h = line.next_arrival(end, MARK(g, cur), (2,))
                while True:
                    assert h is not None and h < clock_next, 'no herald before the next clock echo'
                    if line.echo(h - LAG) == 1 and (h - LAG) % FRAME == cls(MARK(g, OTHER[cur]), 1):
                        break
                    h = line.next_arrival(h+1, MARK(g, cur), (2,))
                assert h == last + D, ('herald at the wrong delay', h - last, D)
                new = OTHER[cur]
                marker = h + LAG
                assert marker % FRAME == cls(MARK(g, new), 0)
                read = next_in_class(h+1, cls(DATA(g, cur), 2))
                write = read + LAG
                assert write % FRAME == cls(DATA(g, new), 0)
                # a park pulse sits in the last park slot before the first data bit
                pulse = write - (cls(DATA(g, new), 0) - cls(PARK[new], 0)) % FRAME
                park, done = None, False
                if marker > stop_at:
                    if not quad_next:
                        if stage == 0 and new == 'B':
                            park, stage = pulse, 1
                        elif stage == 1:
                            park, done = pulse, True
                    else:
                        if stage == 0 and new == 'A':
                            park, stage, count = pulse, 1, 0
                        elif stage == 1:
                            count += 1
                            if count == 4:
                                park, done = pulse, True
                end = self.transduce(read, None, write, marker, park)
                cur, last, gens = new, marker, gens+1
                if done:
                    break
            assert end < clock_next and last < 1.75*2**J
            self.log[-1].update(generations=gens, parked=last, moves=self.moves)
            t = end
        return t


def load(line, J0, D0, row, g_old):
    """The start: the clock, two park pulses and the first word."""
    line.write(0)
    u1 = next_in_class(3*2**(J0-2), cls(PARK['B'], 0))
    u2 = u1 + D0 + LAG
    assert u2 % FRAME == cls(PARK['A'], 0)
    line.write(u1); line.write(u2)
    first = u2 + (cls(DATA(g_old, 'A'), 0) - cls(PARK['A'], 0)) % FRAME
    for j, (l, r) in enumerate(row):
        for k, b in enumerate((1, l, r)):
            if b:
                line.write(first + FRAME*(3*j+k))


def direct(delta, bit, row):
    """Frames of the folded tape, by the sweep of Section 4."""
    state, frames = 0, [(0, bit, list(row))]
    while True:
        move = delta.get((state, bit))
        if move is None:
            return frames
        w, d, nxt = move
        xs = frames[-1][2]
        out = []
        carry = w
        for j in range(len(xs)):
            x = xs[j+1] if j+1 < len(xs) else (0, 0)
            out.append((carry, x[1]) if d == 'R' else (x[0], carry))
            carry = xs[j][0] if d == 'R' else xs[j][1]
        out.append((carry, 0) if d == 'R' else (0, carry))
        out.append((0, 0))
        bit = (xs[0][1] if d == 'R' else xs[0][0]) if xs else 0
        state = nxt
        frames.append((state, bit, out))
        if len(frames) > 5000:
            return frames


MACHINES = {
    # a shuttle: runs right over ones, turns at a zero, runs left, and so on, k times
    'shuttle': {(0, 1): (1, 'R', 0), (0, 0): (1, 'L', 1), (1, 1): (1, 'L', 1), (1, 0): (1, 'R', 0)},
    # a binary counter on the right half-tape that stops when it overflows a marked cell
    'stopper': {(0, 1): (0, 'R', 0), (0, 0): (1, 'L', 1), (1, 0): (0, 'L', 1), (1, 1): (1, 'R', 2),
                (2, 0): (0, 'R', 2), (2, 1): (1, 'R', 3)},
}


def experiment(name, bit, row, zones, J0=27, D0=2**21):
    delta = MACHINES[name]
    frames = direct(delta, bit, row)
    line = Line()
    load(line, J0, D0, row, (J0-1) % 3)
    c = Controller(line, delta, J0, trace=lambda k: frames[k] if k < len(frames) else None)
    c.bit = bit
    try:
        c.run(zones)
        halted = None
    except Halt as e:
        halted = e.args[0]
    return c, frames, halted, line


if __name__ == '__main__':
    zones = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    for name, bit, row in (('shuttle', 1, [(0, 1), (0, 1), (0, 0)]),
                           ('stopper', 1, [(0, 1), (0, 0), (0, 1)])):
        c, frames, halted, line = experiment(name, bit, row, zones)
        print(name, 'moves simulated', c.moves, 'of', len(frames)-1, 'halt slot', halted,
              'writes', len(line.writes))
        for z in c.log:
            print('  ', z)
