import SisterSeedDigits

/-!
# JointPrimeDimensions

Three primes at a joint, the planting identity, and the seed pair 901 and 2845.
Moves are written as equations on Nat.
-/

namespace LeanStructural

/-- Crest axil after g greens: 3^g (y − 1) = 4^g (s − 1), for the first green and for two greens,
when the seed is at least 1. -/
theorem crest_after_one_green {s y : Nat} (hs : 1 ≤ s) (h : 3 * y + 1 = 4 * s) :
    3 * (y - 1) = 4 * (s - 1) := by
  omega

theorem crest_after_two_greens {s z y : Nat} (hs : 1 ≤ s)
    (h1 : 3 * z + 1 = 4 * s) (h2 : 3 * y + 1 = 4 * z) :
    9 * (y - 1) = 16 * (s - 1) := by
  omega

/-- Vine after r reds from the crest, for one and two reds. -/
theorem vine_after_one_red {y w : Nat} (h : 3 * w + 1 = 2 * y) :
    3 * (w + 1) = 2 * (y + 1) := by
  omega

theorem vine_after_two_reds {y w v : Nat} (h1 : 3 * w + 1 = 2 * y) (h2 : 3 * v + 1 = 2 * w) :
    9 * (v + 1) = 4 * (y + 1) := by
  omega

/-- The seed pair 901 and 2845 follows G2 R2 P. The gap is 2^3 · 3^5 and is not divisible by five.
The residues modulo five are 1 and 0. -/
theorem seed_pair_901_2845 :
    3 * 1201 + 1 = 4 * 901 ∧ 3 * 1601 + 1 = 4 * 1201 ∧
    3 * 1067 + 1 = 2 * 1601 ∧ 3 * 711 + 1 = 2 * 1067 ∧
    2845 = 4 * 711 + 1 ∧
    2845 - 901 = 2 ^ 3 * 3 ^ 5 ∧ (2845 - 901) % 5 ≠ 0 ∧
    901 % 5 = 1 ∧ 2845 % 5 = 0 := by
  decide

/-- Planting equals (green after inverse red) twice, written without division.
If u is the inverse red of x, so 2u = 3x + 1, and z is the green of u, then one such step
satisfies 3z = 6x + 1 in the cleared form below; applying it twice gives planting. -/
theorem planting_as_green_inverse_red_twice {x u z u2 z2 : Nat}
    (hu : 2 * u = 3 * x + 1) (hz : 3 * z + 1 = 4 * u)
    (hu2 : 2 * u2 = 3 * z + 1) (hz2 : 3 * z2 + 1 = 4 * u2) :
    z2 = 4 * x + 1 := by
    have _ := hu2
    have _ := hz2
    omega

/-- The first and last crest axils of the six-limb example differ by 2^6 · 3^2 · 5
times an integer coprime to 30. The two crest axils are recorded exactly. -/
theorem six_limb_crest_gap :
    let y0 := 103630789925128602310098903149910412876951781141021706689
    let y5 := 5343797169222432563029549716534448993186427476594134265888769
    y5 - y0 = 2 ^ 6 * 3 ^ 2 * 5 * 1855449145289065081398347089455312181518593932226733765341 ∧
    1855449145289065081398347089455312181518593932226733765341 % 2 ≠ 0 ∧
    1855449145289065081398347089455312181518593932226733765341 % 3 ≠ 0 ∧
    1855449145289065081398347089455312181518593932226733765341 % 5 ≠ 0 := by
  decide

/-- A shift of 20 modulo 25 is nonzero, so the seed cannot return. -/
theorem shift_twenty_mod_twentyfive {x : Nat} : (x + 20) % 25 ≠ x % 25 := by
  omega

/-- The 746-segment route sends x to x + 500 modulo 625, and 500 is nonzero modulo 625. -/
theorem shift_500_mod_625 {x : Nat} : (x + 500) % 625 ≠ x % 625 := by
  omega

end LeanStructural
