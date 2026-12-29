"""Clip routes at the controller terminals and the crossings of memory lines."""

import layout as L

frames = {
    L.I: "eye",
    L.SWAP: "swap",
    L.CW: "cw",
    L.CCW: "ccw",
    L.X: "X",
    L.Y: "Y",
    L.ANTI: "anti",
    (-1, 0, 0, -1): "half",
}


def advance(z, n):
    t, p, m = z
    return t + n, L.offset(p, L.apply(m, (n, n))), m


def labelmap(g):
    net = g.net
    names = [
        "0",
        "1",
        *net["registers"],
        *net["inputs"],
        *(v for v, a, b in net["veto"]),
    ]
    number = {v: i for i, v in enumerate(names)}
    assert len(number) == len(names)
    if g.banks == L.BANKS:
        assert len(names) == 686
    bits = {src: number[v] for v, src in g.src.items()}
    bits[L.End("clockGen", "straight")] = 1
    for a, b in g.links:
        if b.owner.startswith("split"):
            bits[L.End(b.owner, "side")] = bits[L.End(b.owner, "straight")] = bits[a]
    return bits


class Roads(L.Plan):
    """Split every scheduled path into spans with exact endpoint events."""

    def __init__(self, host, serial=None):
        self.host = host
        g = L.Graph(serial)
        self.ids = labelmap(g)
        self.spans = []
        self.tx = L.offset(
            (108, 111) if host == 461 else (106, -101),
            L.offset(L.phys(g.pos["detector"], L.GATE), (1, 0)),
            -1,
        )
        self.through = []
        super().__init__(g)
        assert len(self.spans) == len(g.links) + len(self.through)
        if serial is None:
            assert len(self.spans) == 2097 and len(self.through) == 161
        assert all(len(c) for i, j, a, b, c, x, y in self.spans)

    def encode(self, z):
        t, p, m = z
        x, y = L.offset(p, self.tx)
        return (x, y, frames[m], t - L.BOOT)

    def route(self, i, a, b):
        self.parts = []
        super().route(i, a, b)
        assert self.parts[0][0] == "line" and self.parts[-1][0] == "line"
        fork = 108 if self.host == 461 else 80
        begin = {"loader": 0, "reply": 123, "side": fork, "straight": fork, "out": 104}[
            a.role
        ]
        end = {"top": 124, "bottom": 124, "probe": 126}.get(b.role, 128)
        start = advance(self.port(a), begin)
        stop = advance(self.port(b), -end)
        part = self.parts[0]
        self.parts[0] = ("line", part[1] - begin)
        part = self.parts[-1]
        self.parts[-1] = ("line", part[1] - end)
        pending = []
        z = start
        src = a

        def seal(dst):
            nonlocal start, src, pending
            assert pending and all(n[1] > 0 for n in pending if n[0] == "line")
            self.spans.append(
                (i, self.ids[a], self.encode(start), self.encode(z), pending, src, dst)
            )
            pending = []

        for op in self.parts:
            if op[0] == "pack":
                z = advance(z, 64 + 512 * (L.R + 1))
                z = (z[0] + op[1], *z[1:])
                pending.append(op)
            elif op[0] == "turn":
                dt, p, m = L.corner(*op[1:])
                z = (
                    z[0] + dt // 2,
                    L.offset(z[1], L.apply(z[2], p)),
                    L.compose(z[2], m),
                )
                pending.append(op)
            else:
                u = op[1]
                v = L.axes(z[2])[0]
                _, p, f = z
                col, y = L.xy(p)
                lines = (
                    []
                    if v[0]
                    else sorted(((j + 1) * 40 * L.S - y) * v[1]
                                for j in range(len(self.g.banks)))
                )
                prev = 0
                for dist in lines:
                    if not 128 <= dist <= u - 128:
                        continue
                    pending.append(("line", dist - 128 - prev))
                    z = advance(z, dist - 128 - prev)
                    j = (y + dist * v[1]) // (40 * L.S) - 1
                    tau = z[0] + 128
                    through = (j, tau, col, frames[f], i)
                    self.through.append(through)
                    seal(through)
                    z = advance(z, 256)
                    start = z
                    src = through
                    prev = dist + 128
                z = advance(z, u - prev)
                pending.append(("line", u - prev))
        assert z == stop, (i, z, stop)
        seal(b)

    def add(self, z, word):
        if isinstance(word, int):
            n = word
            self.parts.append(("line", n))
            return advance(z, n)
        a, b = word
        dt, p, m = L.corner(a, b)
        self.parts.append(("turn", a, b))
        return z[0] + dt // 2, L.offset(z[1], L.apply(z[2], p)), L.compose(z[2], m)

    def pocket(self, z, d):
        assert 5 * d <= 4 * L.Q and 511 + 316 * L.R <= d
        tag, n = self.parts.pop()
        assert tag == "line" and n > 64
        self.parts.extend([("line", n - 64), ("pack", d)])
        t, p, m = advance(z, 512 * (L.R + 1))
        return t + d, p, m


def anchor(z):
    x, y, m, t = z
    return f"⟨({x},{y}),.{m},{t}⟩"


def instr(u):
    if u[0] == "turn":
        return f".turn {str(u[1]).lower()} {str(u[2]).lower()}"
    return f".{u[0]} {u[1]}"


def record(s):
    i, j, a, b, c, _, _ = s
    return f"⟨{i},{j},{anchor(a)},{anchor(b)},[" + ", ".join(map(instr, c)) + "]⟩"


def generate(rows, batch=32):
    out = [
        """import HCompiler

/-! Exact clipped chains of the physical drawing. Produced by road.py. -/
namespace CA.Fabric.Path.Table
set_option maxRecDepth 24000
set_option maxHeartbeats 0
"""
    ]
    chunks = []
    for i in range(0, len(rows), batch):
        k = i // batch
        chunk = f"piece{k}"
        chunks.append(chunk)
        out.append(f"def {chunk} : List Span := [")
        out.append(",\n".join("  " + record(s) for s in rows[i : i + batch]) + "]")
        out.append(
            f"theorem good{k} : {chunk}.all Span.check = true := by decide +kernel\n"
        )
    out.append("def pieces : List (List Span) := [" + ", ".join(chunks) + "]")
    out.append("def rows : List Span := pieces.flatten")
    out.append("theorem checked (s : Span) (h : s ∈ rows) : s.check = true := by")
    out.append("  obtain ⟨w,hw,h⟩ := List.mem_flatten.mp h")
    out.append("  suffices w.all Span.check = true from List.all_eq_true.mp this s h")
    out.append("  simp only [pieces,List.mem_cons,List.not_mem_nil,or_false] at hw")
    for k in range(len(chunks) - 1):
        out.append(f"  rcases hw with rfl|hw\n  · exact good{k}")
    out.append(
        f"  rw [hw]; exact good{len(chunks) - 1}"
        if len(chunks) > 1
        else "  rw [hw]; exact good0"
    )
    out.append("""theorem routes_checked (s : Span) (h : s ∈ rows) (bits : Nat → Bool) :
    Connected (s.start.signal bits) (s.stop.signal bits) (s.trips (checked s h) bits) ∧
    Chained (s.trips (checked s h) bits) := s.certified _ bits

#print axioms checked
#print axioms routes_checked
end CA.Fabric.Path.Table""")
    return "\n".join(out) + "\n"
