"""Regenerate the two veto witnesses for intrinsic universality with Lean's CaDiCaL.

Run from lean/ with 'python3 ../data/synthesize.py vetoA' or 'vetoB'.
SAT solves only the even-even case. Lean separately checks every orientation,
all old and incoming bits, the boundary at each tick and exact reset.
"""
from pathlib import Path
import subprocess
import sys
import tempfile


SIDE = 13
SITES = range(SIDE ** 2)
EAST, SOUTH = 90, 162
TRUE, FALSE = 1, -1


class Formula:
    """Signed integers are literals. Variable 1 is fixed to true."""

    def __init__(self):
        self.size = 1
        self.clauses = [[TRUE]]

    def variable(self):
        self.size += 1
        return self.size

    def equal(self, a, b):
        if a != b:
            self.clauses.extend([[-a, b], [a, -b]])

    def conjunction(self, *terms):
        if FALSE in terms:
            return FALSE
        args = [v for v in terms if v != TRUE]
        if not args:
            return TRUE
        if len(args) == 1:
            return args[0]
        v = self.variable()
        self.clauses.append([v] + [-a for a in args])
        self.clauses.extend([-v, a] for a in args)
        return v

    def solve(self):
        prefix = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "witness.cnf"
            with path.open("w") as file:
                print("p cnf", self.size, len(self.clauses), file=file)
                for clause in self.clauses:
                    print(*clause, 0, file=file)
            result = subprocess.run([Path(prefix) / "bin/cadical", "-q", path],
                                    capture_output=True, text=True)
        if result.returncode != 10:
            raise RuntimeError(f"Expected SAT, got {result.returncode}: {result.stderr}")
        return {int(v) for line in result.stdout.splitlines() if line.startswith("v ")
                for v in line[2:].split()}


def synthesize(operation):
    f = Formula()
    kinds = [f.variable() for _ in SITES]
    rest = [(f.variable(), f.variable()) for _ in SITES]

    def step(state, west, north):
        new = []
        for i in SITES:
            y, x = divmod(i, SIDE)
            h = i + (-1 if y % 2 == 0 else 1)
            v = i + (-SIDE if x % 2 == 0 else SIDE)
            row = state[h][0] if h // SIDE == y else (west if i == 78 else FALSE)
            col = state[v][1] if v in SITES else (north if i == 6 else FALSE)
            main, other = (col, row) if i % 2 else (row, col)
            gate = f.conjunction(kinds[i], main, -other)
            output = -f.conjunction(-gate, -f.conjunction(-kinds[i], other))
            new.append((output, gate) if i % 2 else (gate, output))
        return new

    def quiet(state):
        for line in range(SIDE):
            f.equal(state[line*SIDE + (0 if line % 2 else 12)][0], FALSE)
            f.equal(state[(0 if line % 2 else 156) + line][1], FALSE)

    def equal(s, t):
        for i in SITES:
            for j in range(2):
                f.equal(s[i][j], t[i][j])

    def display(p, q):
        state = rest.copy()
        if p:
            state[EAST] = (TRUE, TRUE)
        if q:
            state[SOUTH] = (rest[SOUTH][0], TRUE)
        return state

    quiet(rest)
    f.equal(rest[EAST][1], FALSE)
    inputs = [(True, False), (False, True), (True, True)]
    # Only the internal copy of the old east bit could affect the first tick.
    # For vetoA keep the boundary quiet but allow internal motion at rest.
    if operation == "vetoA":
        equal(step(display(True, True), FALSE, FALSE), step(rest, FALSE, FALSE))
        inputs.insert(0, (False, False))
    else:
        equal(step(rest, FALSE, FALSE), rest)
        equal(step(display(True, True), FALSE, FALSE), rest)
    for a, b in inputs:
        state = rest
        for tick in range(21):
            state = step(state, TRUE if tick == 0 and a else FALSE,
                         TRUE if tick == 0 and b else FALSE)
            if tick < 20:
                quiet(state)
        result = (a and not b, b) if operation == "vetoA" else (a, b and not a)
        equal(state, display(*result))

    model = f.solve()
    return tuple(sum(1 << i for i in SITES if bits[i] in model)
                 for bits in (kinds, *zip(*rest)))


def rotate(mask):
    return sum(1 << ((12 - i % SIDE)*SIDE + i // SIDE) for i in SITES if mask >> i & 1)


def main():
    if sys.argv[1:] not in (["vetoA"], ["vetoB"]):
        sys.exit("Pass vetoA or vetoB.")
    operation = sys.argv[1]
    masks = synthesize(operation)
    for x, y in [("false", "false"), ("true", "false"), ("true", "true"), ("false", "true")]:
        print(f'  | .{operation}, {x}, {y} => ({", ".join(map(hex, masks))})')
        gate, horizontal, vertical = masks
        masks = rotate(gate), rotate(vertical), rotate(horizontal)


if __name__ == "__main__":
    main()
