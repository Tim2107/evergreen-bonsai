import JointIndependence
import SisterSeedFamily

/-!
# HiddenPlanting

The hidden planting: the collar path through 31, the predictions of the three
stretches, the remainder rule modulo three that locates a bearer, and the
neighbour determinant used for the shoot-count bound.
-/

namespace LeanStructural

/-- Page 1. The open path from 103 through the collar at 31.
Green: 3 next + 1 = 4 x. Red: 3 next + 1 = 2 x. Planting: next = 4 x + 1. -/
theorem collar_path_through_31 :
    3 * 137 + 1 = 4 * 103 ∧ 3 * 91 + 1 = 2 * 137 ∧ 3 * 121 + 1 = 4 * 91 ∧
    3 * 161 + 1 = 4 * 121 ∧ 3 * 107 + 1 = 2 * 161 ∧ 3 * 71 + 1 = 2 * 107 ∧
    3 * 47 + 1 = 2 * 71 ∧ 3 * 31 + 1 = 2 * 47 ∧ 125 = 4 * 31 + 1 ∧
    3 * 83 + 1 = 2 * 125 ∧ 3 * 55 + 1 = 2 * 83 ∧ 3 * 73 + 1 = 4 * 55 ∧
    3 * 97 + 1 = 4 * 73 ∧ 3 * 129 + 1 = 4 * 97 := by
  decide

/-- Page 1. At 31 the untravelled continuation is one green to 41 and one red to the vine 27. -/
theorem collar_continuation : 3 * 41 + 1 = 4 * 31 ∧ 3 * 27 + 1 = 2 * 41 := by
  decide

/-- Page 2. Reading back from 83: 3 * 125 + 1 = 2^3 * 47, which recovers the red
from 47 to 31 and the planting from 31 to 125. -/
theorem read_back_recovers_planting : 3 * 125 + 1 = (2 ^ 3) * 47 ∧ 3 * 31 + 1 = 2 * 47 ∧ 125 = 4 * 31 + 1 := by
  decide

/-- Page 2. Five reds alone have first odd input 485. Undoing four odd steps from 485
gives 155, the prediction of the middle stretch. -/
theorem middle_stretch_prediction :
    3 * 485 + 1 = (2 ^ 4) * 91 ∧ 3 * 91 + 1 = 2 * 137 ∧ 3 * 137 + 1 = 4 * 103 ∧
    3 * 103 + 1 = 2 * 155 := by
  decide

/-- Page 2. The last stretch starts at 83 and nine odd steps back reach 103. -/
theorem last_stretch_prediction :
    3 * 83 + 1 = 2 * 125 ∧ 3 * 125 + 1 = (2 ^ 3) * 47 ∧ 3 * 47 + 1 = 2 * 71 ∧
    3 * 71 + 1 = 2 * 107 ∧ 3 * 107 + 1 = 2 * 161 ∧ 3 * 161 + 1 = 4 * 121 ∧
    3 * 121 + 1 = 4 * 91 ∧ 3 * 91 + 1 = 2 * 137 ∧ 3 * 137 + 1 = 4 * 103 := by
  decide

/-- Page 4, added rule. A legal green needs remainder 1 modulo three. -/
theorem green_needs_one_mod_three {x y : Nat} (h : 3 * y + 1 = 4 * x) : x % 3 = 1 := by
  omega

/-- Page 4, added rule. A legal red needs remainder 2 modulo three. -/
theorem red_needs_two_mod_three {x y : Nat} (h : 3 * y + 1 = 2 * x) : x % 3 = 2 := by
  omega

/-- Page 4, added rule. Planting changes the remainder modulo three:
4 w + 1 and w never have the same remainder modulo three. -/
theorem planting_changes_remainder_mod_three (w : Nat) : (4 * w + 1) % 3 ≠ w % 3 := by
  omega

/-- Page 4, added rule. At most one of a bearer w and its planted node 4 w + 1
can fit the next colour, because the two colours need different remainders. -/
theorem at_most_one_fits_next_colour (w : Nat) :
    ¬ (w % 3 = (4 * w + 1) % 3) := by
  omega

/-- Page 6. The two neighbouring fractions have cross-products differing by 1. -/
theorem neighbour_determinant :
    10439860591 * 65470613321 = 103768467013 * 6586818670 + 1 := by
  decide

/-- Page 6. The two denominators sum to the shoot count, and the two numerators
sum to the doubling count of the page 5 example. -/
theorem neighbour_sums :
    65470613321 + 6586818670 = 72057431991 ∧
    103768467013 + 10439860591 = 114208327604 := by
  decide

/-- Page 5. The example has 42,150,895,611 greens: doublings minus shoots minus two. -/
theorem example_greens : 114208327604 - 72057431991 - 2 = 42150895611 := by
  decide

/-- Page 5. The three stretches use 47 + 59 + 74 = 180 colours. -/
theorem one_hundred_eighty_colours : 47 + 59 + 74 = 180 := by
  decide

/-- Majority counting. If at most K of 2 K + 1 stretches contain a planting,
at least K + 1 stretches are free of plantings, and those predict the same node. -/
theorem majority_count {K planted : Nat} (h : planted ≤ K) :
    K + 1 ≤ (2 * K + 1) - planted := by
  omega

/-- Page 4. For m ≥ 10 the exponent comparison 2 m + 9 + 15 m < 18 m holds. -/
theorem exponent_comparison {m : Nat} (hm : 10 ≤ m) : 2 * m + 9 + 15 * m < 18 * m := by
  omega

end LeanStructural
