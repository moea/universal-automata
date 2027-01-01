"""Run the second controller for finite starts from its printed definition.

The controller is transcribed from the supplement (the table of its control part,
the rules below it, and the table for the interpreter in the article). The program
checks it in three ways.

1. The printed netlist agrees with the table that Lean uses, and it gives the
   next registers and the outputs of the definition for random register values.
2. The recursion of the zones in Section 10 of the article satisfies the bounds
   of the lemma on the zones, in many zones.
3. Started with the history Omega_0, the controller writes exactly the history
   that the article defines, and it halts in the slot given there. This is run
   for U15 and for random machines with 15 states.

An optional argument a (at most 37) extends the run of a machine without halting
to slot 2^a. Each further unit takes about five times as long.
"""
from functools import lru_cache
from heapq import heappop, heappush
from random import Random
import re
import sys

from controller import ROOT, decision_tree, printed_u15, rows

MODES = OFF, IDLE, ARMED, WAIT1, WAIT2, PENDING, ACTIVE, HALTED = range(8)
NAMES = ("mode g j n k c stop new r u dir scan seek run flush pad left right valid "
         "first carry saved hold late").split()


def controller(table):
    """The printed definition for an instruction table. The result maps the
    registers, the residue chi, the sample beta and the enable bit to the next
    registers, the write in the next slot and the halt bit."""
    def step(old, chi, beta, enable=0):
        s = dict(zip(NAMES, old))
        t = dict(s)
        g, j, c, mode = s["g"], s["j"], s["c"], s["mode"]
        rho1, rho2, rho3 = (262, 70, 259) if j % 2 else (134, 326, 131)
        nu = (8 + 3*g, 200 + 3*g)
        less = max(s["n"] - 1, 0)
        write = halt = False
        start = None
        if mode == OFF and enable:
            t["mode"] = IDLE
        elif mode == IDLE and chi in (128, 256) and beta:
            t.update(g=(g + 1) % 3, j=(j + 1) % 4, mode=ARMED)
        elif mode == ARMED and chi == 2:
            write, t["mode"] = True, WAIT1
        elif mode == WAIT1 and beta and chi == (rho1 if j == 1 else rho2):
            t.update(n=17 if j == 1 else 5, mode=WAIT2)
        elif mode == WAIT2:
            if beta and chi == rho1:
                start = dict(c=0, stop=0, new=1, k=0)
            elif chi == nu[1]:
                write, t["n"] = s["n"] == 1, less
        elif mode == PENDING:
            if chi == nu[c]:
                t["n"] = less
                if s["n"] == 1:
                    write = True
                    t.update(r=(0,)*5, mode=IDLE if s["k"] == 1 else ACTIVE)
            if chi == 5 + 192*c and s["n"] == 1 and s["k"] in (1, 5):
                write = True
        elif mode == ACTIVE:
            if chi == nu[c] + 65:
                t["r"] = (beta, *s["r"][:4])
            if chi == nu[c] + 129 and beta and s["r"][4]:
                if s["k"]:
                    k = s["k"] - 1 if j == 0 else 1
                else:
                    k = 5 if s["stop"] and c == (j == 0) else 0
                start = dict(c=1 - c, new=0, k=k)
        if mode in (PENDING, ACTIVE) and chi == rho3 and beta:
            t["stop"] = 1

        if start:
            rule = table[s["u"], s["scan"]]
            if rule is None:
                halt, t["mode"] = True, HALTED
            else:
                bit, right, state = rule
                t.update(start, n=5, mode=PENDING, u=state, dir=int(right), carry=bit,
                         seek=1, hold=0, late=0)
        sample = (146 + 3*((g + 2) % 3) + 128*(j % 2) if s["new"] else
                  146 + 3*g + 192*(1 - c))
        if start is None and chi == sample:
            left, right, run, flush, pad, seek = (
                s[name] for name in "left right run flush pad seek".split())
            fresh = not left and not right and bool(beta and seek or run or flush or pad)
            carry, taken = s["carry"] and (run or flush), beta and run and s["valid"]
            first, second = (carry, taken) if s["dir"] else (taken, carry)
            t.update(left=int(fresh), right=left, late=s["hold"],
                     hold=int(bool(not left and not right and (run or flush or pad) or
                                   left and first or right and second)))
            if fresh:
                t["valid"] = beta
            if left:
                t["first"] = beta
            if right:
                if seek:
                    t["scan"] = beta if s["dir"] else s["first"]
                if run:
                    t["carry"] = s["saved"]
                t.update(saved=s["first"] if s["dir"] else beta, seek=0,
                         run=int(bool(seek or run and s["valid"])),
                         flush=int(bool(run and not s["valid"])), pad=flush)
        if chi == nu[c] + 9 and s["late"]:
            write = True
        return tuple(t[name] for name in NAMES), write, halt
    return step


def phases(g, j, c):
    """All residues at which registers with these values can change or write."""
    nu = 8 + 3*g + 192*c
    return {2, 5 + 192*c, 128, 256, 131, 259, 134, 262, 70, 326, 200 + 3*g, nu, nu + 9,
            nu + 65, nu + 129, 146 + 3*((g + 2) % 3), 274 + 3*((g + 2) % 3),
            146 + 3*g + 192*(1 - c)}


# The residues at which a reply is used.
HEARD = ({128, 256, 131, 259, 134, 262, 70, 326} |
         {(x + 3*g + 192*c) % 384 for x in (73, 137, 146) for g in range(3) for c in (0, 1)} |
         {274 + 3*g for g in range(3)})


# --- the netlist -------------------------------------------------------------

OUTPUTS = 415, 782, 783   # halt bit, requests for a write and for a probe


def printed_netlist():
    source = (ROOT / "papers/finite-start/netlist-zone.tex").read_text()
    vetoes = {}
    for label in ("tab:zone-netlist", "tab:zone-netlist-2"):
        for head, *cells in rows(source, rf"\label{{{label}}}"):
            for digit, cell in enumerate(cells):
                if head and cell:
                    vetoes[10*int(head) + digit] = tuple(map(int, cell.split(",")))
    table = rows(source, "% registers")
    wires, names, drivers = ([cell.strip("$") for row in table if row[0] == key
                              for cell in row[1:] if cell]
                             for key in ("Signal", "Register", "Driver"))
    return vetoes, list(map(int, wires)), names, list(map(int, drivers))


def check_netlist(cases=150_000, seed=1):
    u15 = printed_u15()
    vetoes, wires, names, drivers = printed_netlist()
    source = (ROOT / "lean/Strong/Zone/ZoneLogicTable.lean").read_text()
    lean_drivers = source.split("def source (i : Fin 50) : Nat :=", 1)[1].split("def veto", 1)[0]
    lean_vetoes = source.split("def veto (i : Fin 729) : Nat × Nat :=", 1)[1].split("end CA", 1)[0]
    if (wires != list(range(2, 52)) or drivers != decision_tree(lean_drivers, 50) or
            vetoes != dict(enumerate(decision_tree(lean_vetoes, 729), 55))):
        raise ValueError("The printed netlist differs from Zone/ZoneLogicTable.lean")

    step, rand = controller(u15), Random(seed)

    def bits(registers, chi):
        s = dict(zip(NAMES, registers))
        s[r"\chi"], s["m"] = chi % 128, s["mode"]
        result = []
        for name in names:
            stem, _, index = re.sub(r"\\reg ?|[{}]", "", name).partition("_")
            if name == r"[\chi\equiv1]":
                value = chi % 3 == 1
            elif name == r"[\chi\equiv2]":
                value = chi % 3 == 2
            elif stem == "r":
                value = s["r"][int(index)]
            elif index:
                value = s[stem] >> int(index) & 1
            else:
                value = s[stem]
            result.append(int(value))
        return result

    columns, expected = [0]*53, [0]*53
    for case in range(cases):
        g, j, c = rand.randrange(3), rand.randrange(4), rand.getrandbits(1)
        chi = rand.choice(sorted(phases(g, j, c))) if case % 4 else rand.randrange(384)
        registers = (rand.randrange(8), g, j, rand.choice((0, 1, 2, 5, rand.randrange(18))),
                     rand.randrange(6), c, rand.getrandbits(1), rand.getrandbits(1),
                     tuple(rand.getrandbits(1) for _ in range(5)), rand.randrange(15),
                     *(rand.getrandbits(1) for _ in range(14)))
        enable, load, reply = (rand.getrandbits(1) for _ in range(3))
        new, write, halt = step(registers, chi, 1 - reply, enable)
        after = (chi + 1) % 384
        for k, bit in enumerate((*bits(registers, chi), enable, load, reply)):
            columns[k] |= bit << case
        for k, bit in enumerate((*bits(new, after), halt, write or load, after % 3 != 0)):
            expected[k] |= bit << case
    full = (1 << cases) - 1
    signal = [0, full, *columns]
    for n in range(55, 784):
        a, b = vetoes[n]
        signal.append(~signal[a] & signal[b])
    outputs = [signal[n] for n in (*drivers, *OUTPUTS)]
    if outputs != expected:
        wrong = [k for k in range(53) if outputs[k] != expected[k]]
        raise ValueError(f"The netlist differs from the definition at {wrong}")
    return cases



# --- the printed history -----------------------------------------------------

def sweep(table, state, scan, word):
    """One move of the machine, as in the definition of a frame."""
    rule = table[state, scan]
    if rule is None:
        return None
    bit, right, target = rule
    x = [bit, *(pair[0] for pair in word), 0, 0, 0]      # x[i + 1] is x_i
    y = [bit, *(pair[1] for pair in word), 0, 0, 0]
    size = range(len(word) + 2)
    if right:
        return target, y[1], [(x[i], y[i + 2]) for i in size]
    return target, x[1], [(x[i + 2], y[i]) for i in size]


def ones(word):
    return [3*i + k for i, (x, y) in enumerate(word) for k, bit in enumerate((1, x, y)) if bit]


def delay(J):
    return 2**(2*((J - 1)//4) + 9)


def start(a0, word):
    """Omega_0 and the data J, t_1, t_2, n of the first zone."""
    J = 4*a0 + 1
    if a0 < 8 or delay(J) < 8192*(len(word) + 2):
        raise ValueError("a_0 is too small")
    u1 = 3*2**(J - 2) + 6
    u2 = u1 + delay(J) + 6400
    return ({0, u1, u2} | {u2 + 12 + 3*((J - 1) % 3) + 384*a for a in ones(word)},
            (J, u1 + 2**(J - 1), u2 + 2**(J - 1), 0))


class Zone:
    """The slots of one zone. The constructor checks the bounds of the lemma."""
    def __init__(self, J, t1, t2, n, b):
        self.J, self.t2, self.n, self.g = J, t2, n, J % 3
        lam, eps = delay(J), 256 if J % 2 else 128
        self.lam, self.period, self.y = lam, lam + 1600, 1923 + 3*self.g - eps
        self.theta = 2**J + 3 + eps
        end = self.theta + 2**(J - 1)
        K = max(2, (end - self.h(1))//self.period)
        while self.h(K) <= end:
            K += 1
        if self.h(K - 1) > end:
            raise ValueError("K is not the least number")
        self.K, four = K, J % 4 == 0
        self.K1 = K if (K % 2 == 0) == four else K + 1
        self.K2 = self.K1 + (4 if four else 1)
        self.next = J + 1, self.parking(self.K1) + 2**J, self.parking(self.K2) + 2**J, n + self.K2 + 1

        low, high, ratio = 5*2**J, 25*2**J, 2**J//lam
        checks = [
            self.mu(-1) == t1 + self.y + 4800*(J % 4 == 1), t2 % 384 == 6 + eps,
            low < 4*t1, 4*t2 <= low + 28*lam, 2**22*n <= 9*(4*lam + 2**17*ratio),
            ratio >= 256, 2**((J - 1) % 4)*lam == 2**17*ratio,
            (K - 1)*lam <= 2**J//4 + 259, 32*(self.K2 + 1) <= 9*ratio,
            16*(self.mu(self.K2 + 1) + 2*lam) < high, low < 4*end, 16*end < high,
            4608*(b + 2*(n + self.K2 + 1)) <= lam]
        if not all(checks):
            raise ValueError(f"The bounds fail in zone {J}: {checks}")

    def mu(self, k):
        return self.t2 + self.y + k*self.period

    def h(self, k):
        return self.mu(k - 1) + self.lam if k else self.t2

    def parking(self, k):
        return self.mu(k) - 3 - 3*self.g


def history(table, a0, state, scan, word, last):
    """The history of the article up to slot `last`, the halt slots, and the zones."""
    result, data = start(a0, word)
    b, frame, zones = len(word), (state, scan, word), []
    while True:
        z = Zone(*data, b)
        if z.theta > last:
            return {q for q in result if q <= last}, [], zones
        zones.append((z.J, z.K, z.K1, z.K2))
        result |= {z.theta, z.mu(-1)}
        for k in range(z.K2 + 1):
            if z.h(k) > last:
                break
            frame = sweep(table, *frame)
            if frame is None:
                return {q for q in result if q <= last}, [z.h(k)], zones
            result.add(z.mu(k))
            result.update(z.mu(k) + 9 + 384*a for a in ones(frame[2]))
            if k in (z.K1, z.K2):
                result.add(z.parking(k))
        data = z.next


def run(table, a0, state, scan, word, last):
    """The writes and the halt slots of the controller up to slot `last`. Slots in
    which neither the residue nor an echo can have an effect are skipped."""
    step = controller(table)

    @lru_cache(maxsize=1 << 18)
    def active(s):
        alone, heard = [], set()
        for chi in phases(*(s[NAMES.index(name)] for name in "gjc")):
            if step(s, chi, 0) != (s, False, False):
                alone.append(chi)
            if step(s, chi, 1) != (s, False, False):
                heard.add(chi)
        return alone, heard

    J = 4*a0 + 1
    begin = dict.fromkeys(NAMES, 0) | dict(g=(J - 1) % 3, j=(J - 1) % 4, r=(0,)*5, u=state, scan=scan)
    s = tuple(begin[name] for name in NAMES)
    writes, halts, echoes = set(), [], []

    def put(slot):
        writes.add(slot)
        for a in range((last - slot).bit_length()):
            if (slot + 2**a) % 384 in HEARD:
                heappush(echoes, slot + 2**a)

    for slot in start(a0, word)[0]:
        put(slot)
    q, enable = 0, 2**J - 2
    while True:
        alone, heard = active(s)
        now = min((q + (chi - q) % 384 for chi in alone), default=last + 1)
        if q <= enable:
            now = min(now, enable)
        beta = 0
        while echoes and echoes[0] <= now:
            slot, parity = echoes[0], 0
            while echoes and echoes[0] == slot:
                heappop(echoes)
                parity ^= 1
            if parity and slot >= q and (slot == now or slot % 384 in heard):
                now, beta = slot, 1
                break
        if now > last:
            return writes, halts
        s, write, halt = step(s, now % 384, beta, int(now == enable))
        if halt:
            halts.append(now)
        if write and now < last:
            put(now + 1)
        q = now + 1


def check_run(table, a0, state, scan, word, last):
    writes, halts, zones = history(table, a0, state, scan, word, last)
    if run(table, a0, state, scan, word, last) != (writes, halts):
        raise ValueError("The controller does not write the history of the article")
    return halts, zones


def check_zones(starts=range(8, 24), count=100):
    for a0 in starts:
        b = delay(4*a0 + 1)//8192 - 2
        data = start(a0, [(0, 0)])[1]
        for _ in range(count):
            data = Zone(*data, b).next
    return len(starts)*count


def check_phases(table, seed=2):
    """The residues outside `phases` have no effect, and replies matter in HEARD only."""
    step, rand = controller(table), Random(seed)
    for _ in range(300):
        g, j, c = rand.randrange(3), rand.randrange(4), rand.getrandbits(1)
        s = (rand.randrange(8), g, j, rand.choice((0, 1, 5, 17)), rand.randrange(6), c,
             rand.getrandbits(1), rand.getrandbits(1), tuple(rand.getrandbits(1) for _ in range(5)),
             rand.randrange(15), *(rand.getrandbits(1) for _ in range(14)))
        for chi in range(384):
            none, echo = step(s, chi, 0), step(s, chi, 1)
            if chi not in phases(g, j, c) and not none == echo == (s, False, False):
                raise ValueError(f"The residue {chi} has an effect")
            if chi not in HEARD and none != echo:
                raise ValueError(f"The reply at the residue {chi} has an effect")


def main(top=34):
    print(f"The printed netlist agrees with Lean and, in {check_netlist()} random cases, "
          "with the definition.")
    u15, rand = printed_u15(), Random(3)
    check_phases(u15)
    print(f"The bounds for the zones hold in {check_zones()} zones.")
    word = [(rand.getrandbits(1), rand.getrandbits(1)) for _ in range(30)]
    check_run(u15, 8, 0, 0, word, 2**34 - 1)
    # This machine halts after exactly m moves on a word with m - 1 ones to the right.
    runner = {(u, bit): (1, True, (u + 1) % 15) if bit else None for u in range(15) for bit in (0, 1)}
    for m in (1, 2, 62, 63, 64, 65, 66, 120, 193, 194):
        halts, _ = check_run(runner, 8, 0, 1, [(0, 1)]*(m - 1) or [(0, 0)], 2**36)
        if len(halts) != 1 or halts[0] >= 2**34 + 2**27*m*m:
            raise ValueError(f"Unexpected halt slots {halts} after {m} moves")
    for _ in range(10):
        table = {(u, bit): (rand.getrandbits(1), rand.random() < .5, rand.randrange(15))
                 for u in range(15) for bit in (0, 1)}
        table[rand.randrange(15), rand.getrandbits(1)] = None
        word = [(rand.getrandbits(1), rand.getrandbits(1)) for _ in range(rand.randrange(1, 40))]
        check_run(table, 8, rand.randrange(15), rand.getrandbits(1), word, 2**34 - 1)
    never = {(u, bit): (bit, bool((u + bit) % 2), (u + 1) % 15) for u in range(15) for bit in (0, 1)}
    _, zones = check_run(never, 8, 3, 1, [(0, 1)], 2**top - 1)
    print("The controller writes the history of the article in all runs. Zones (J, K, K_1, K_2) "
          f"of the longest run: {zones}")


if __name__ == "__main__":
    main(*map(int, sys.argv[1:2]))
