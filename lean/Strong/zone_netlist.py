"""Zone controller as a VETO netlist. Run with python3 -B.

The device follows the zone schedule on one memory diagonal. Its registers
are the slot modulo 384, a mode, the zone index modulo three and modulo four,
a counter of phase occurrences, a few flags, a five-bit shift register, the
serial interpreter of serial_netlist.py and two one-bit latches.

At slot q, first is the enable pulse, load is the start write for slot q+1
and reply is the raw return for slot q. Probe and write drive slot q+1, halt
is immediate. All registers start empty.

ZoneDevice is the reference model: the transition function that the netlist
has to follow. compare() replays the gate list against it from random states.
"""

from functools import reduce
from random import Random

from netlist import Circuit, U15

OFF, IDLE, ARMED, WAIT1, WAIT2, PEND, ACT, HALTED = range(8)
DATA = ("scan", "seek", "run", "tail", "pad", "left", "right", "valid", "payload",
        "carry", "saved")


class ZoneDevice:
    """Reference transition function. Fields are small integers and bits."""

    def __init__(self, **kw):
        self.ph = 0
        self.mode = OFF
        self.g = 0          # zone index modulo 3
        self.j4 = 0         # zone index modulo 4
        self.cnt = 0        # occurrences of the target phase still to come
        self.cur = 0        # parity of the current generation
        self.stop = 0
        self.g0 = 0         # the current generation is the first of its zone
        self.pc = 0         # park counter: 5 first park, 1 last park, 0 none
        self.r = [0]*5
        self.q = 0          # interpreter state
        self.right_move = 0
        for k in DATA:
            setattr(self, k, 0)
        self.hold = 0
        self.l2 = 0
        self.wr = 0         # the write of this slot, decided in the slot before
        self.__dict__.update(kw)

    # phases
    def odd(self): return self.j4 & 1
    def pA(self): return 262 if self.odd() else 134
    def pB(self): return 70 if self.odd() else 326
    def scl(self): return 259 if self.odd() else 131
    def mph(self, c): return 9 + 3*self.g + 192*c
    def pph(self, c): return 6 + 192*c
    def wph(self): return 73 + 3*self.g + 192*self.cur
    def hph(self): return 137 + 3*self.g + 192*self.cur
    def rp(self):
        if self.g0:
            return (274 if self.odd() else 146) + 3*((self.g + 2) % 3)
        return 146 + 3*self.g + 192*(1 - self.cur)
    def wp(self): return 18 + 3*self.g + 192*self.cur

    def live(self):
        return U15[self.scan][self.q] is not None

    # phases one slot before a write
    def tph(self, c): return 8 + 3*self.g + 192*c      # before a marker
    def pre_park(self, c): return 5 + 192*c
    def pre_wp(self): return 17 + 3*self.g + 192*self.cur

    def query(self): return self.ph % 3 != 0

    def decide(self):
        """The write of the next slot. It depends on the state only."""
        ctl = (self.mode == ARMED and self.ph == 2) or \
            (self.mode == WAIT2 and self.cnt == 1 and self.ph == self.tph(1)) or \
            (self.mode == PEND and self.cnt == 1 and
             (self.ph == self.tph(self.cur) or
              (self.pc in (1, 5) and self.ph == self.pre_park(self.cur))))
        return bool(ctl or (self.ph == self.pre_wp() and self.l2))

    def events(self, e):
        t2 = self.mode == WAIT2 and self.ph == self.pA() and e
        her = self.mode == ACT and self.ph == self.hph() and e and self.r[4]
        return t2, her

    def alarm(self, r):
        e = not r
        t2, her = self.events(e)
        return bool((t2 or her) and not self.live())

    # interpreter, as Data.sent, Data.sample and Data.launch of LogicState.lean
    def sent(self, b):
        put = self.carry and (self.run or self.tail)
        take = b and self.run and self.valid
        return bool(((self.run or self.tail or self.pad) and not self.left and not self.right)
                    or (self.left and (put if self.right_move else take))
                    or (self.right and (take if self.right_move else put)))

    def sample(self, b):
        a = self
        capture = (not a.left) and (not a.right) and ((b and a.seek) or a.run or a.tail or a.pad)
        near = b if a.right_move else a.payload
        far = a.payload if a.right_move else b
        new = dict(
            left=capture, right=a.left,
            valid=b if capture else a.valid,
            payload=b if a.left else a.payload,
            scan=near if (a.right and a.seek) else a.scan,
            seek=a.seek and not a.right,
            run=(a.seek or (a.run and a.valid)) if a.right else a.run,
            tail=(a.run and not a.valid) if a.right else a.tail,
            pad=a.tail if a.right else a.pad,
            saved=far if a.right else a.saved,
            carry=a.saved if (a.right and a.run) else a.carry)
        return {k: int(bool(v)) for k, v in new.items()}

    def next(self, pulse, r):
        """The state in the next slot."""
        e = int(not r)
        n = ZoneDevice(**{k: (list(v) if isinstance(v, list) else v)
                          for k, v in self.__dict__.items()})
        n.ph = (self.ph + 1) % 384
        n.wr = int(self.decide())
        t2, her = self.events(e)
        reset = (t2 or her) and self.live()
        m = self.mode
        if m == OFF:
            if pulse:
                n.mode = IDLE
        elif m == IDLE:
            if self.ph in (128, 256) and e:
                n.mode, n.g, n.j4 = ARMED, (self.g + 1) % 3, (self.j4 + 1) % 4
        elif m == ARMED:
            if self.ph == 2:
                n.mode = WAIT1
        elif m == WAIT1:
            if self.ph == (self.pA() if self.j4 == 1 else self.pB()) and e:
                n.mode, n.cnt = WAIT2, (17 if self.j4 == 1 else 5)
        elif m == WAIT2:
            if t2:
                if self.live():
                    n.mode, n.cnt, n.cur, n.stop, n.pc, n.g0 = PEND, 5, 0, 0, 0, 1
                else:
                    n.mode = HALTED
            elif self.ph == self.tph(1):
                n.cnt = max(self.cnt - 1, 0)
        elif m == PEND:
            n.stop = int(self.stop or (self.ph == self.scl() and e))
            if self.ph == self.tph(self.cur):
                if self.cnt == 1:
                    n.mode = IDLE if self.pc == 1 else ACT
                    n.cnt = 0
                    n.r = [0]*5
                else:
                    n.cnt = max(self.cnt - 1, 0)
        elif m == ACT:
            if self.ph == self.wph():
                n.r = [e] + self.r[:4]
            elif her:
                if self.live():
                    quad_next = self.j4 == 0
                    n.mode, n.cnt, n.cur, n.g0 = PEND, 5, 1 - self.cur, 0
                    if self.pc:
                        n.pc = self.pc - 1 if quad_next else 1
                    else:
                        n.pc = 5 if (self.stop and self.cur == int(quad_next)) else 0
                else:
                    n.mode = HALTED
            else:
                n.stop = int(self.stop or (self.ph == self.scl() and e))
        # the interpreter
        if reset:
            w, d, s = U15[self.scan][self.q]
            n.q, n.right_move, n.carry, n.seek = s, int(d == 1), w, 1
            n.hold = n.l2 = 0
        elif self.ph == self.rp():
            n.__dict__.update(self.sample(e))
            n.hold, n.l2 = int(self.sent(e)), self.hold
        return n

    def packed(self):
        bits = {f"ph{i}": self.ph >> i & 1 for i in range(7)}
        bits.update(t0=self.ph % 3 == 1, t1=self.ph % 3 == 2)
        bits.update({f"m{i}": self.mode >> i & 1 for i in range(3)})
        bits.update({f"z{i}": self.g >> i & 1 for i in range(2)})
        bits.update({f"j{i}": self.j4 >> i & 1 for i in range(2)})
        bits.update({f"c{i}": self.cnt >> i & 1 for i in range(5)})
        bits.update(cur=self.cur, stop=self.stop, gen0=self.g0)
        bits.update({f"pc{i}": self.pc >> i & 1 for i in range(3)})
        bits.update({f"r{i}": self.r[i] for i in range(5)})
        bits.update({f"q{i}": self.q >> i & 1 for i in range(4)})
        bits.update(move=self.right_move)
        bits.update({k: getattr(self, k) for k in DATA})
        bits.update(hold=self.hold, l2=self.l2)
        return {k: bool(v) for k, v in bits.items()}


class ZoneCircuit(Circuit):
    def build(self):
        R, N, V = self.reg, self.link, self.veto
        first, load, reply = map(self.port, ("first", "load", "reply"))
        neg = {"0": "1", "1": "0"}
        self.sections = []
        self.named = {}

        def mark(name):
            self.sections.append((name, len(self.nodes)))

        def name(**wires):
            """Record named signals. The Lean proof cuts the circuit at them."""
            for key, wire in wires.items():
                assert key not in self.named
                self.named[key] = wire

        def inv(x):
            if x not in neg:
                y = V(x, "1")
                neg[x], neg[y] = y, x
            return neg[x]

        def both(x, *xs):
            return reduce(lambda a, b: V(inv(b), a), xs, x)

        def either(*xs):
            return inv(reduce(lambda a, b: V(b, a), xs, "1"))

        def mux(c, x, y):
            """x if c else y, in four gates."""
            if x == "0":
                return V(c, y)
            if x == "1":
                return either(c, y)
            if y == "0":
                return both(x, c)
            if y == "1":
                return either(inv(c), x)
            return V(V(x, c), inv(V(y, inv(c))))

        e = inv(reply)
        name(echo=e)

        # Registers, in the order of ZoneDevice.packed.
        ph = [R(f"ph{i}") for i in range(7)]
        tr0, tr1 = R("t0"), R("t1")
        mo = [R(f"m{i}") for i in range(3)]
        g = [R(f"z{i}") for i in range(2)]
        j = [R(f"j{i}") for i in range(2)]
        c = [R(f"c{i}") for i in range(5)]
        cur, stop, g0 = map(R, ("cur", "stop", "gen0"))
        pc = [R(f"pc{i}") for i in range(3)]
        r = [R(f"r{i}") for i in range(5)]
        state = [R(f"q{i}") for i in range(4)]
        move = R("move")
        scan, seek, run, tail, pad, left, right, valid, payload, carry, saved = map(R, DATA)
        hold, l2 = R("hold"), R("l2")

        # The slot modulo 384 is kept as the slot modulo 128, seven bits
        # 64*b6 + w, and the slot modulo three. A write class has residue
        # zero modulo three, and its echoes at odd and even powers of two
        # have residues two and one with the same residue modulo 128.
        carries = ["1"]
        for bit in ph:
            carries.append(both(bit, carries[-1]))
        for i, bit in enumerate(ph):
            # bit xor carry, as (bit or carry) and not the next carry
            N(bit, V(carries[i+1], either(bit, carries[i])))
        N(tr0, V(tr1, inv(tr0)))
        N(tr1, tr0)
        mark("slot counter")

        t = [V(tr1, inv(tr0)), tr0, tr1]
        b6 = ph[6]
        tb = {(a, b): both(t[a], b6 if b else inv(b6)) for a in range(3) for b in range(2)}
        hi = [both(*(ph[3+k] if a >> k & 1 else inv(ph[3+k]) for k in range(3)))
              for a in range(4)]
        lo = [both(*(ph[k] if a >> k & 1 else inv(ph[k]) for k in range(3)))
              for a in range(8)]

        def low(w):
            return both(hi[w >> 3], lo[w & 7])

        # Decoded registers.
        mode = [both(*(mo[k] if a >> k & 1 else inv(mo[k]) for k in range(3)))
                for a in range(8)]
        gs = [V(g[1], inv(g[0])), V(g[1], g[0]), V(g[0], g[1])]
        odd = j[0]
        quad = V(j[1], j[0])                 # zone index 1 modulo 4
        quad_next = V(j[1], inv(j[0]))       # zone index 0 modulo 4

        def by_g(base, sel=gs):
            return either(*(both(low(base + 3*k), sel[k]) for k in range(3)))

        pre_lo = by_g(8)                     # 8 + 3g, the slot before a marker
        mark_lo = by_g(9)                    # 9 + 3g
        wpre_lo = by_g(17)                   # 17 + 3g, the slot before a data write
        data_lo = by_g(18)                   # 18 + 3g
        old_lo = by_g(18, gs[1:] + gs[:1])   # 18 + 3((g+2) mod 3)
        mark("phase decoders")

        # Residue modulo three of an echo of the parity of the zone.
        t_odd = mux(odd, t[1], t[2])
        chan = mux(cur, tb[2, 1], tb[2, 0])      # the slot before a write of this channel
        at_clock = both(inv(t[0]), inv(b6), low(0))
        at_time = both(tb[2, 0], low(2))
        at_pA = both(t_odd, inv(b6), low(6))
        at_pB = both(t_odd, b6, low(6))
        at_stop = both(t_odd, inv(b6), low(3))
        at_dummy = both(tb[2, 1], pre_lo)
        at_mark = both(chan, pre_lo)
        at_park = both(chan, low(5))
        at_write = both(chan, wpre_lo)
        at_watch = both(mux(cur, tb[1, 0], tb[1, 1]), mark_lo)
        at_herald = both(mux(cur, tb[2, 1], tb[2, 0]), mark_lo)
        at_read = mux(g0, both(t_odd, inv(b6), old_lo),
                      both(mux(cur, tb[2, 0], tb[2, 1]), data_lo))
        name(at_clock=at_clock, at_time=at_time, at_pA=at_pA, at_pB=at_pB, at_stop=at_stop,
             at_dummy=at_dummy, at_mark=at_mark, at_park=at_park, at_write=at_write,
             at_watch=at_watch, at_herald=at_herald, at_read=at_read)
        name(**{f"mode{k}": mode[k] for k in range(8)})
        name(quad=quad, quad_next=quad_next)
        mark("phase tests")

        # Counters.
        c_one = V(c[4], V(c[3], V(c[2], V(c[1], c[0]))))
        borrow = ["1"]
        for bit in c:
            borrow.append(V(bit, borrow[-1]))
        c_zero = borrow[5]
        c_dec = [either(borrow[k+1], V(borrow[k], bit)) for k, bit in enumerate(c)]
        pc_zero = V(pc[2], V(pc[1], inv(pc[0])))
        pc_one = V(pc[2], V(pc[1], pc[0]))
        pc_mark = V(pc[1], pc[0])            # the park counter is 1 or 5
        pb = ["1"]
        for bit in pc:
            pb.append(V(bit, pb[-1]))
        pc_dec = [either(pb[k+1], V(pb[k], bit)) for k, bit in enumerate(pc)]
        name(c_one=c_one, c_zero=c_zero, pc_zero=pc_zero, pc_one=pc_one, pc_mark=pc_mark)
        name(**{f"c_dec{k}": c_dec[k] for k in range(5)})
        name(**{f"pc_dec{k}": pc_dec[k] for k in range(3)})
        mark("counters")

        # The interpreter's table.
        select = [both(*(v if q >> k & 1 else inv(v) for k, v in enumerate(state)))
                  for q in range(15)]
        dead = both(scan, select[9])

        def decode(test):
            terms = []
            for q, sel in enumerate(select):
                a, b = (ins is not None and test(*ins) for ins in (U15[0][q], U15[1][q]))
                if a or b:
                    terms.append(sel if a and b else V(scan if a else inv(scan), sel))
            return either(*terms)

        rom_q = [decode(lambda w, d, q, k=k: q >> k & 1) for k in range(4)]
        rom_d = decode(lambda w, d, q: d == 1)
        rom_w = decode(lambda w, d, q: w)
        name(dead=dead, rom_d=rom_d, rom_w=rom_w)
        name(**{f"rom_q{k}": rom_q[k] for k in range(4)})
        mark("table")

        # Events.
        t2 = both(mode[WAIT2], at_pA, e)
        her = both(mode[ACT], at_herald, e, r[4])
        event = either(t2, her)
        halt = both(event, dead)
        reset = V(dead, event)
        t2live = V(dead, t2)
        launch = V(dead, her)
        clock = both(mode[IDLE], at_clock, e)
        timed = both(mode[ARMED], at_time)
        t1 = both(mode[WAIT1], mux(quad, at_pA, at_pB), e)
        tick2 = both(mode[WAIT2], at_dummy)
        tickp = both(mode[PEND], at_mark)
        marker = both(tickp, c_one)
        shift = both(mode[ACT], at_watch)
        stop_echo = both(at_stop, e, either(mode[PEND], V(shift, V(her, mode[ACT]))))

        name(ev_t2=t2, ev_her=her, ev_halt=halt, ev_reset=reset, ev_t2live=t2live,
             ev_launch=launch, ev_clock=clock, ev_timed=timed, ev_t1=t1, ev_tick2=tick2,
             ev_tickp=tickp, ev_marker=marker, ev_shift=shift, ev_stop=stop_echo)

        # Next mode.
        to = {
            IDLE: either(V(clock, mode[IDLE]), both(mode[OFF], first), both(marker, pc_one)),
            ARMED: either(clock, V(timed, mode[ARMED])),
            WAIT1: either(timed, V(t1, mode[WAIT1])),
            WAIT2: either(t1, V(t2, mode[WAIT2])),
            PEND: either(reset, V(marker, mode[PEND])),
            ACT: either(V(pc_one, marker), V(her, mode[ACT])),
            HALTED: either(mode[HALTED], halt),
        }
        for k in range(3):
            N(mo[k], either(*(to[a] for a in to if a >> k & 1)))
        mark("mode")

        # Zone index.
        N(g[0], mux(clock, gs[0], g[0]))
        N(g[1], mux(clock, gs[1], g[1]))
        N(j[0], mux(clock, inv(j[0]), j[0]))
        N(j[1], mux(both(clock, j[0]), inv(j[1]), j[1]))

        # Phase counter: 5 after a park echo or a herald, 17 after the first
        # park echo of a zone whose delay has changed.
        dec = V(c_zero, either(tick2, tickp))
        set17 = both(t1, quad)
        set5 = either(reset, V(quad, t1))
        setany = either(reset, t1)
        rest = [either(setany, c[0]), V(setany, c[1]), either(set5, V(set17, c[2])),
                V(setany, c[3]), either(set17, V(set5, c[4]))]
        for k in range(5):
            N(c[k], mux(dec, c_dec[k], rest[k]))

        # Flags.
        N(cur, either(both(launch, inv(cur)), V(reset, cur)))
        N(stop, V(t2live, either(stop, stop_echo)))
        N(g0, either(t2live, V(launch, g0)))
        first_park = both(stop, mux(quad_next, cur, inv(cur)))
        park = [mux(pc_zero, first_park, mux(quad_next, pc_dec[0], "1")),
                mux(pc_zero, "0", both(quad_next, pc_dec[1])),
                mux(pc_zero, first_park, both(quad_next, pc_dec[2]))]
        for k in range(3):
            N(pc[k], mux(launch, park[k], V(t2live, pc[k])))
        for k in range(5):
            N(r[k], V(marker, mux(shift, e if k == 0 else r[k-1], r[k])))
        mark("control registers")

        # The interpreter, as in serial_netlist.py.
        sample = V(reset, at_read)
        name(ev_sample=sample)
        for k, reg in enumerate(state):
            N(reg, mux(reset, rom_q[k], reg))
        N(move, mux(reset, rom_d, move))
        flag = V(right, V(left, "1"))
        capture = both(sample, flag, either(both(e, seek), run, tail, pad))
        N(left, either(capture, V(sample, left)))
        N(right, mux(sample, left, right))
        N(valid, mux(capture, e, valid))
        N(payload, mux(both(sample, left), e, payload))
        end = both(sample, right)
        near, far = mux(move, e, payload), mux(move, payload, e)
        N(scan, mux(both(end, seek), near, scan))
        N(seek, either(reset, V(end, seek)))
        N(run, mux(end, either(seek, both(run, valid)), run))
        N(tail, mux(end, V(valid, run), tail))
        N(pad, mux(end, tail, pad))
        N(saved, mux(end, far, saved))
        N(carry, mux(either(reset, both(end, run)), mux(reset, rom_w, saved), carry))
        put = both(carry, either(run, tail))
        take = both(e, run, valid)
        sent = either(both(either(run, tail, pad), flag),
                      both(left, mux(move, put, take)),
                      both(right, mux(move, take, put)))
        N(hold, V(reset, mux(sample, sent, hold)))
        N(l2, V(reset, mux(sample, hold, l2)))
        mark("interpreter")

        # Pins. The write of the next slot is decided from the registers.
        write = either(load, timed, both(tick2, c_one), marker,
                       both(mode[PEND], c_one, at_park, pc_mark), both(at_write, l2))
        probe = inv(tr1)      # the next slot is not divisible by three
        self.outputs.update(halt=halt, write=write, probe=probe)
        mark("pins")
        assert all(src is not None for src in self.ff.values())
        return self

    def graph(self):
        graph = super().graph()
        from collections import Counter
        uses = Counter(self.ff.values())
        uses.update(self.outputs.values())
        for _, a, b in graph["veto"]:
            uses.update((a, b))
        graph["forks"] = sum(n-1 for x, n in uses.items() if x != "0") + 2
        return graph


def evaluate(graph, wires):
    for v, a, b in graph["veto"]:
        wires[v] = (not wires[a]) and wires[b]


def random_device(rand):
    d = ZoneDevice(ph=rand.randrange(384), mode=rand.randrange(8), g=rand.randrange(3),
                   j4=rand.randrange(4), cnt=rand.choice([0, 1, 1, 2, 5, 17, rand.randrange(18)]),
                   cur=rand.getrandbits(1), stop=rand.getrandbits(1), g0=rand.getrandbits(1),
                   pc=rand.randrange(6), r=[rand.getrandbits(1) for _ in range(5)],
                   q=rand.randrange(15), right_move=rand.getrandbits(1),
                   hold=rand.getrandbits(1), l2=rand.getrandbits(1))
    for k in DATA:
        setattr(d, k, rand.getrandbits(1))
    # Put the slot on a phase that the device examines, most of the time.
    if rand.random() < 0.8:
        d.ph = rand.choice([2, 128, 256, d.pA(), d.pB(), d.scl(), d.tph(0), d.tph(1),
                            d.pre_park(0), d.pre_park(1), d.wph(), d.hph(), d.rp(),
                            d.pre_wp(), 383, 0])
    return d


def compare(graph, trials, seed=0):
    """From random states and inputs: the registers latch the packed next state and
    the three pins are the alarm and the write and query of the next slot."""
    rand = Random(seed)
    regs = list(graph["registers"].items())
    outputs = graph["outputs"]
    seen = set()
    for _ in range(trials):
        d = random_device(rand)
        first, load, reply = (bool(rand.getrandbits(1)) for _ in range(3))
        wires = {"0": False, "1": True, "first": first, "load": load, "reply": reply}
        wires.update(d.packed())
        evaluate(graph, wires)
        n = d.next(first, reply)
        want = n.packed()
        for reg, src in regs:
            assert wires[src] == want[reg], (reg, d.__dict__, first, load, reply)
        assert wires[outputs["halt"]] == d.alarm(reply), ("halt", d.__dict__, reply)
        assert wires[outputs["write"]] == (load or d.decide()), ("write", d.__dict__, first, reply)
        assert wires[outputs["probe"]] == n.query(), ("probe", d.__dict__)
        seen.add((d.mode, n.mode))
    return seen


def trace(graph, stimuli):
    """Run the gate list from the empty registers beside the reference."""
    d = ZoneDevice()
    wires = dict.fromkeys(graph["registers"], False)
    regs = list(graph["registers"].items())
    outputs = graph["outputs"]
    for first, load, reply in stimuli:
        assert {k: wires[k] for k in graph["registers"]} == d.packed()
        wires.update({"0": False, "1": True, "first": first, "load": load, "reply": reply})
        evaluate(graph, wires)
        n = d.next(first, reply)
        assert wires[outputs["halt"]] == d.alarm(reply)
        assert wires[outputs["write"]] == (load or d.decide())
        assert wires[outputs["probe"]] == n.query()
        wires.update({reg: wires[src] for reg, src in regs})
        d = n
    return d


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    circuit = ZoneCircuit().build()
    graph = circuit.graph()
    print(len(graph["veto"]), "VETOs,", len(graph["registers"]), "registers,",
          graph["forks"], "forks")
    last = 0
    for name, n in circuit.sections:
        print(f"  {name}: {n - last} gates before pruning")
        last = n
    pairs = compare(graph, 400000)
    print("Checked 400000 random states and inputs;", len(pairs), "mode transitions seen")
    rand = Random(1)
    d = trace(graph, ((q == 5, bool(rand.getrandbits(1)), rand.random() < 0.9)
                      for q in range(200000)))
    print("Followed the reference for 200000 slots from the empty registers, final mode", d.mode)
