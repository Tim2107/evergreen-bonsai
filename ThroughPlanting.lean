import LimbReadings

/-!
# ThroughPlanting

The factor that survives planting, the two-collar example with remaining
factor 41, the row difference, and the two collar shapes.
-/

namespace LeanStructural

/-- Page 1. The old factors of the first three matches: 7 to 13, 61 to 109, 115 to 205. -/
theorem old_factor_matches :
    9 * 13 = 16 * 7 + 5 ∧ 9 * 109 = 16 * 61 + 5 ∧ 9 * 205 = 16 * 115 + 5 := by
  decide

/-- Page 1. If 9 k = 16 j + 2 then 9 (6 k + 1) = 16 (6 j + 1) + 5. -/
theorem old_factor_relation {j k : Nat} (h : 9 * k = 16 * j + 2) :
    9 * (6 * k + 1) = 16 * (6 * j + 1) + 5 := by
  omega

/-- Page 1. The row difference W(j) = 7 j + 2 equals 9 (k − j), and W(k) = 16 (k − j). -/
theorem row_difference {j k : Nat} (h : 9 * k = 16 * j + 2) :
    7 * j + 2 = 9 * (k - j) ∧ 7 * k + 2 = 16 * (k - j) := by
  omega

/-- Page 3. The two-collar route from 4,353,173. -/
theorem two_collar_path :
    3 * 2902115 + 1 = 2 * 4353173 ∧ 3 * 1934743 + 1 = 2 * 2902115 ∧
    7738973 = 4 * 1934743 + 1 ∧ 3 * 5159315 + 1 = 2 * 7738973 ∧
    3 * 3439543 + 1 = 2 * 5159315 ∧ 3 * 4586057 + 1 = 4 * 3439543 ∧
    3 * 3057371 + 1 = 2 * 4586057 ∧ 3 * 2038247 + 1 = 2 * 3057371 ∧
    3 * 1358831 + 1 = 2 * 2038247 ∧ 3 * 905887 + 1 = 2 * 1358831 ∧
    3 * 1207849 + 1 = 4 * 905887 ∧ 4831397 = 4 * 1207849 + 1 := by
  decide

/-- Page 3. The adjusted difference at the start is 14,119,324,488 = 2^3 · 3^16 · 41. -/
theorem start_adjusted_difference : 14119324488 = (2 ^ 3) * (3 ^ 16) * 41 := by
  decide

/-- Page 3. The second pass from 4,831,397 reaches the vine 3,393,243 after six shoots. -/
theorem second_pass :
    3 * 3220931 + 1 = 2 * 4831397 ∧ 3 * 2147287 + 1 = 2 * 3220931 ∧
    8589149 = 4 * 2147287 + 1 ∧ 3 * 5726099 + 1 = 2 * 8589149 ∧
    3 * 3817399 + 1 = 2 * 5726099 ∧ 3 * 5089865 + 1 = 4 * 3817399 ∧
    3 * 3393243 + 1 = 2 * 5089865 ∧ 3393243 = 3 * 1131081 := by
  decide

/-- Page 4. The same-shape matches starting at row 208: adjusted values 1,458, 2,592, 4,608, 8,192. -/
theorem row_208_values :
    7 * 208 + 2 = 1458 ∧ 7 * 370 + 2 = 2592 ∧ 7 * 658 + 2 = 4608 ∧ 7 * 1170 + 2 = 8192 ∧
    1458 = 2 * (3 ^ 6) ∧ 2592 = (2 ^ 5) * (3 ^ 4) ∧ 4608 = (2 ^ 9) * (3 ^ 2) ∧ 8192 = 2 ^ 13 := by
  decide

/-- Page 6. Modulo seven the shorter collar route adds 5 and the longer one adds 0. -/
theorem collar_routes_mod_seven :
    (16 + 6 * 9) % 7 = 0 ∧ (11 + 5 * 9) % 7 = 0 := by
  decide

/-- Page 7. All ordered lists of 35 shorter and 14 longer limbs: binomial(49, 14). -/
theorem mixed_order_count : fact 49 = 675248872536 * fact 14 * fact 35 := by
  decide

/-- Page 7. The three outcomes add up to all orders. -/
theorem mixed_outcomes : 578784747891 + 82683535410 + 13780589235 = 675248872536 := by
  decide

/-- Page 9. Two shorter limbs followed by a longer one decrease: 16^2 · 16384 < 9^2 · 59049. -/
theorem three_shorter_forced : 16 ^ 2 * 16384 < 9 ^ 2 * 59049 := by
  decide

/-- Page 9. The product of the two moduli is the spacing 2,579,890,176. -/
theorem two_sided_spacing : 2 ^ 17 * 3 ^ 9 = 2579890176 ∧
    2314810781 % (2 ^ 17) = 79261 ∧ 2314810781 % (3 ^ 9) = 11249 := by
  decide

/-- Page 11. The neighbouring fractions have cross products differing by one. -/
theorem count_determinant :
    559354985063349638253833 * 238098600277180262081417 =
    530546186814391037486820 * 251027417238302685249748 + 1 := by
  decide

/-- Page 11. The bound 5,463,988,740,061,161,144,848,347 is the total of five times the lower pair plus twice the upper pair. -/
theorem planting_bound :
    5 * 530546186814391037486820 + 2 * 559354985063349638253833 +
    5 * 238098600277180262081417 + 2 * 251027417238302685249748 =
    5463988740061161144848347 := by
  decide

end LeanStructural
