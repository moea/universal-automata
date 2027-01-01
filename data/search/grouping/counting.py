"""The inequalities in the proof of Theorem 3.14, in exact integer arithmetic.

usage: python3 -B counting.py
"""


def D(q):
    return q**5 * (q.bit_length() - 1)


def records_slowdown(k, R, g):
    """Number of records with slowdown at most g, for an alphabet of 2^k states: the slowdown h,
    the shift and the six configurations within distance 8Rh of the corner."""
    return sum((2 * R * h) ** 2 * 2 ** (6 * k * (16 * R * h) ** 2) for h in range(1, g + 1))


def records_area(k, w):
    """Number of records with side at most w: the side j and the six configurations within
    distance 2j of the corner."""
    return sum(2 ** (6 * k * (4 * j) ** 2) for j in range(1, w + 1))


if __name__ == "__main__":
    for k in range(1, 5):
        for g in range(1, 7):
            for R in range(1, 4):
                assert records_slowdown(k, R, g) <= 2 ** (1541 * k * R * R * g * g)
        for w in range(1, 40):
            assert records_area(k, w) <= 2 ** (97 * k * w * w)
    print("records: at most 2^(1541 k R^2 g^2) and 2^(97 k w^2)")

    worst = max((D(q) / D((q - 9) // 2), q) for q in range(13, 20000))
    for q in range(13, 20000):
        m = (q - 9) // 2
        assert m >= 2 and 2 * m + 9 <= q <= 7 * m and D(q) <= 67228 * D(m)
    print(f"q = 13..19999: q <= 7m and D_q <= 67228 D_m; largest quotient {worst[0]:.0f} at q = {worst[1]}")
    assert (12 - 9) // 2 < 2

    # the choice of one member that is hard for both costs, among m^(m^5) >= 2^D_m members
    for m in (2, 3, 4, 5, 6):
        for k in (1, 23):
            d = D(m)
            w = max(w for w in range(d) if 97 * k * w * w <= d - 2)
            g = max(g for g in range(d) if 1541 * k * g * g <= d - 2)
            assert records_area(k, w) + records_slowdown(k, 1, g) < 2**d <= m ** m**5
            assert d <= 98 * k * (w + 1) ** 2 and d <= 1542 * k * (g + 1) ** 2
    print("one member avoids both small blocks and small slowdowns")
