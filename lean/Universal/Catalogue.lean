/-! The ten wire constructions of Theorem A and the Rule 110 circuits of
Theorem D. Both builds use these lists in Section 3.4. TheoremA.lean adds
the three particle constructions to rulesA to obtain allIntrinsic. -/
namespace CA

def rulesA : List Nat := [3312, 3320, 3728, 3736, 3760, 3768, 3792, 3800, 3824, 3832]

def rulesD : List Nat := [452, 1476, 1736, 1808, 1816, 1872, 1880, 1988, 3200, 3208, 3216, 3232, 3240, 3248, 3264, 3272, 3280, 3296, 3304, 3712, 3720, 3744, 3776, 3784, 3808]

end CA
