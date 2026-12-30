"""Convert square-grid rule numbers between the papers and Lean.

Wolfram, A New Kind of Science, p. 928, orders the twelve symmetry
classes by their first appearance in the full neighbourhood table.
Lean's Rule.ofNat groups all births before all survivals. The two
numberings describe exactly the same 4096 rules.
"""
import argparse


# From least to most significant bit of a Wolfram number.
#       B0 S0 B1 B2o S1 S2o B2a B3 B4 S2a S3 S4
ORDER = (0, 6, 1, 3, 7, 9, 2, 4, 5, 8, 10, 11)


def from_lean(n):
    """Number the cross rule encoded by Rule.ofNat n as in the papers."""
    if not 0 <= n < 4096:
        raise ValueError(f"Expected a rule in 0..4095, got {n}")
    return sum(((n >> k) & 1) << i for i, k in enumerate(ORDER))


def to_lean(n):
    """Return the identifier used in Lean, code, data files and paths."""
    if not 0 <= n < 4096:
        raise ValueError(f"Expected a rule in 0..4095, got {n}")
    return sum(((n >> i) & 1) << k for i, k in enumerate(ORDER))


def check():
    """Recover the bit order from all 32 crosses and check every rule."""
    # Wolfram's first class is the all-live cross, assigned the high bit.
    # First occurrences in descending order determine successive high bits.
    order = []
    for word in range(31, -1, -1):
        left, up, centre, down, right = map(int, f"{word:05b}")
        count = left + up + down + right
        kind = count + (count > 2 or (count == 2 and left == right))
        index = 6 * centre + kind
        if index not in order:
            order.append(index)
    order.reverse()
    if tuple(order) != ORDER:
        raise ValueError(f"Wrong neighbourhood order, expected {order}")
    for n in range(4096):
        if to_lean(from_lean(n)) != n or from_lean(to_lean(n)) != n:
            raise ValueError(f"Rule number does not round-trip at {n}")
    if from_lean(3824) != 3506 or from_lean(3312) != 3474:
        raise ValueError("Check the S2o bit in the Banks examples")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--from-lean", action="store_true",
                        help="convert Lean identifiers to Wolfram numbers instead")
    parser.add_argument("numbers", type=int, nargs="+", metavar="N")
    args = parser.parse_args()
    convert = from_lean if args.from_lean else to_lean
    try:
        print(*(convert(n) for n in args.numbers))
    except ValueError as error:
        parser.error(str(error))
