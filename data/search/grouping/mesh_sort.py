"""The sorting algorithm on arrays of 0 and 1: R x W, W = s*s, s divides R.

Checks the quantities used in the proof on random and adversarial inputs: after the third
column sort the numbers of zeros of two columns differ by at most 2s, after the fourth by at
most 6, and each exchange of a snake row sort with a column sort halves that number,
rounded up. The last row sort then leaves the array sorted in snake order.
"""
import sys
import numpy as np

def check(s, R, A):
    W = s * s
    r, x = np.arange(R)[:, None], np.arange(W)[None, :]
    cs = lambda A: np.sort(A, 0)
    rs = lambda A: np.sort(A, 1)
    def sn(A):
        A = np.sort(A, 1); A[1::2] = A[1::2, ::-1]; return A
    i1 = x // s * s + (x % s + s - r % s) % s
    i2 = (x // s + s - r % s) % s * s + x % s
    i3 = r // s * s + (r % s + s - x % s) % s
    spread = lambda A: int(np.ptp((A == 0).sum(0)))
    row = np.broadcast_to(r, (R, W)); col = np.broadcast_to(x, (R, W))
    A = cs(A); A = cs(A[row, i1]); A = cs(A[row, i2]); a = spread(A)
    assert a <= 2 * s, a
    A = rs(A); A = rs(A[i3, col]); A = cs(A[row, i2]); b = spread(A)
    assert b <= 6, b
    d = 6
    for _ in range(3):
        A = cs(sn(A)); d = (d + 1) // 2
        assert spread(A) <= d
    A = sn(A)
    A[1::2] = A[1::2, ::-1]
    assert (np.diff(A.ravel()) >= 0).all()
    return a, b

if __name__ == "__main__":
    rng = np.random.default_rng(0)
    worst = {}
    for s, Rs in ((2, (2, 4, 8)), (4, (4, 8, 12, 16)), (6, (6, 12, 36)), (8, (8, 24, 64)), (16, (16, 64, 256))):
        for R in Rs:
            W = s * s; m = [0, 0]
            for it in range(4000 if s < 16 else 300):
                p = rng.random()
                kind = it % 4
                if kind == 0: A = rng.random((R, W)) < p
                elif kind == 1: A = np.arange(R)[:, None] >= rng.integers(0, R + 1, W)[None, :]
                elif kind == 2: A = np.repeat(rng.random((R, s)) < p, s, 1)
                else: A = np.broadcast_to(rng.random(W) < p, (R, W)) ^ (rng.random((R, W)) < .02)
                a, b = check(s, R, A.astype(np.uint8)); m = [max(m[0], a), max(m[1], b)]
            worst[s, R] = tuple(m)
    print("all sorted; largest spread after the third and fourth column sort:", worst)
