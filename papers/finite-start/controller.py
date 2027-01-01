"""Check the printed tables of the first controller for finite starts.

The instructions of U15, the vetoes and the drivers are read from the LaTeX
sources and compared with the netlist that Lean uses. The printed vetoes are
then evaluated for every controller state and input and compared with the
definition of the controller in the article, which is transcribed below.
"""
from itertools import product
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2]
BITS = ("armed stop scan dir short skip seek run flush pad left right valid "
        "first carry saved hold").split()
LATEX = {rf"\reg{{{name}}}": name for name in BITS}


def rows(source, mark):
    """The cells of the first tabular after the given mark."""
    body = source.split(mark, 1)[1].split(r"\bottomrule", 1)[0]
    return [[cell.strip() for cell in line.split(r"\\", 1)[0].split("&")]
            for line in body.splitlines() if "&" in line]


def printed_u15():
    source = (ROOT / "papers/finite-start/finite-start.tex").read_text()
    table = {row[0]: row[1:] for row in rows(source, r"\label{tab:u15}")}
    result = {}
    for bit, state in product((0, 1), range(15)):
        cell = table[f"on {bit}"][state]
        match = re.fullmatch(r"([01])([LR])(\d+)", cell)
        if not match and cell != "---":
            raise ValueError(f"Malformed U15 entry {cell}")
        result[state, bit] = match and (int(match[1]), match[2] == "R", int(match[3]))
    return result


def reference_u15():
    source = (ROOT / "lean/Strong/netlist.py").read_text()
    lines = re.findall(r'"((?:[cb][LR]\d+|-)(?: (?:[cb][LR]\d+|-)){14})"', source)
    if len(lines) != 2:
        raise ValueError("Cannot read U15 from lean/Strong/netlist.py")
    return {(state, bit): None if cell == "-" else
            (int(cell[0] == "b"), cell[1] == "R", int(cell[2:]))
            for bit, line in enumerate(lines) for state, cell in enumerate(line.split())}


def printed_netlist():
    source = (ROOT / "papers/finite-start/netlist.tex").read_text()
    vetoes = {}
    for head, *cells in rows(source, r"\label{tab:netlist}"):
        for digit, cell in enumerate(cells):
            if head and cell:
                vetoes[10 * int(head) + digit] = tuple(map(int, cell.split(",")))
    table = rows(source, "% registers")
    wires, names, drivers = ([cell for row in table if row[0] == key for cell in row[1:]]
                             for key in ("Signal", "Register", "Driver"))
    names = [LATEX.get(name.strip("$"), name.strip("$").replace("_", "")) for name in names]
    return vetoes, list(map(int, wires)), names, list(map(int, drivers))


def decision_tree(text, size):
    """Values of a Lean definition by nested tests `if i.val < m`."""
    tokens = re.findall(r"if|i\.val|<|then|else|\d+|[(),]", text)
    values, at = {}, 0

    def take(*expected):
        nonlocal at
        if tuple(tokens[at:at + len(expected)]) != expected:
            raise ValueError("Unexpected form of a netlist table in Lean")
        at += len(expected)

    def number():
        nonlocal at
        at += 1
        return int(tokens[at - 1])

    def read(low, high):
        if tokens[at:at + 2] == ["(", "if"]:
            take("(", "if", "i.val", "<")
            middle = number()
            take("then")
            read(low, middle)
            take("else")
            read(middle, high)
            take(")")
        elif high - low != 1:
            raise ValueError("Incomplete netlist table in Lean")
        elif tokens[at] == "(":
            take("(")
            first = number()
            take(",")
            values[low] = first, number()
            take(")")
        else:
            values[low] = number()

    read(0, size)
    if at != len(tokens):
        raise ValueError("Unexpected end of a netlist table in Lean")
    return [values[i] for i in range(size)]


def reference_netlist():
    source = (ROOT / "lean/Strong/Serial/LogicTable.lean").read_text()
    drivers = source.split("def source (i : Fin 27) : Nat :=", 1)[1].split("def veto", 1)[0]
    vetoes = source.split("def veto (i : Fin 314) : Nat × Nat :=", 1)[1].split("end CA", 1)[0]
    return decision_tree(vetoes, 314), decision_tree(drivers, 27)


def compare():
    """Compare the netlist with the definition. An integer holds one bit for
    each of the 2^17 values of the one-bit registers."""
    u15 = printed_u15()
    if u15 != reference_u15():
        raise ValueError("The printed U15 table differs from lean/Strong/netlist.py")
    vetoes, wires, names, drivers = printed_netlist()
    lean_vetoes, lean_drivers = reference_netlist()
    if (vetoes != dict(enumerate(lean_vetoes, 32)) or drivers != lean_drivers or
            wires != list(range(2, 29))):
        raise ValueError("The printed netlist differs from Serial/LogicTable.lean")

    size = 1 << len(BITS)
    full = (1 << size) - 1
    base = {}
    for k, name in enumerate(BITS):
        block = 1 << k
        base[name] = full // ((1 << 2 * block) - 1) * (((1 << block) - 1) << block)

    def mux(test, yes, no):
        return test & yes | ~test & no

    def const(value):
        return full if value else 0

    def encode(phase, states):
        code = {f"p{i}": const(i < phase <= i + 6) for i in range(6)}
        for i in range(4):
            code[f"u{i}"] = 0
            for state, where in states.items():
                code[f"u{i}"] |= where if state >> i & 1 else 0
        return code

    cases = 0
    for phase, state, *inputs in product(range(12), range(15), (0, 1), (0, 1), (0, 1)):
        enable, load, reply = map(const, inputs)
        old = base | encode(phase, {state: full})
        signal = [0, full, *(old[name] for name in names), enable, load, reply]
        for n in range(32, 346):
            a, b = vetoes[n]
            signal.append(~signal[a] & signal[b])

        beta = full ^ reply
        new = dict(base)
        new["armed"] |= enable
        command = old["armed"] & beta & const(phase in (4, 8))
        states, halt, new["skip"] = {state: full}, 0, 0
        for bit in (0, 1):
            here = command & ~old["stop"] & (old["scan"] if bit else ~old["scan"])
            if u15[state, bit] is None:
                new["stop"] |= here
                halt |= here
                continue
            write, right, target = u15[state, bit]
            states[state] &= ~here
            states[target] = states.get(target, 0) | here
            for name, value in dict(dir=right, carry=write, seek=1, skip=1,
                                    short=phase == 8).items():
                new[name] = mux(here, const(value), new[name])

        sample = ~command & ~old["skip"] & mux(old["short"], const(phase == 3), const(phase == 5))
        left, right, run, flush = (old[name] for name in ("left", "right", "run", "flush"))
        busy = run | flush | old["pad"]
        fresh = ~left & ~right & (beta & old["seek"] | busy)
        c, v = old["carry"] & (run | flush), beta & run & old["valid"]
        move = old["dir"]
        update = {
            "left": fresh,
            "right": left,
            "valid": mux(fresh, beta, old["valid"]),
            "first": mux(left, beta, old["first"]),
            "scan": mux(right & old["seek"], mux(move, beta, old["first"]), old["scan"]),
            "saved": mux(right, mux(move, old["first"], beta), old["saved"]),
            "carry": mux(right & run, old["saved"], old["carry"]),
            "seek": mux(right, 0, old["seek"]),
            "run": mux(right, old["seek"] | run & old["valid"], run),
            "flush": mux(right, run & ~old["valid"], flush),
            "pad": mux(right, flush, old["pad"]),
            "hold": (~left & ~right & busy | left & mux(move, c, v) | right & mux(move, v, c)),
        }
        for name, value in update.items():
            new[name] = mux(sample, value, new[name])
        new |= encode((phase + 1) % 12, states)

        probe = const(phase in (2, 3, 4, 7))
        write = load | old["hold"] & mux(old["short"], const(phase == 8), const(phase == 10))
        if (any(signal[wire] != new[name] for wire, name in zip(drivers, names)) or
                (signal[85], signal[42], signal[345]) != (halt, probe, write)):
            raise ValueError(f"The netlist differs from the definition in phase {phase}, "
                             f"state {state}, for the inputs {inputs}")
        cases += size
    return cases


if __name__ == "__main__":
    print(f"The printed tables agree with Lean and with the definition in {compare()} cases.")
