import HiddenPlanting

/-!
# BearerPositions

Which bearer could close the circle: the collar example at 31, the G2 R2
counterexample at seed 901, the labels modulo 35, the two surviving orders,
and the hidden-section examples.
-/

namespace LeanStructural

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Page 1. The integer for endpoints 103 and 129 is 157,883,904 = 3^8 * 2^9 * 47. -/
theorem collar_integer_factors : 157883904 = (3 ^ 8) * (2 ^ 9) * 47 := by
  decide

/-- Page 1. The collar path through 31, with the planting from 31 to 125. -/
theorem bearer_collar_path :
    3 * 31 + 1 = 2 * 47 ∧ 125 = 4 * 31 + 1 ∧ 3 * 83 + 1 = 2 * 125 := by
  decide

/-- Page 2. The G2 R2 stand from seed 901: 901, 1201, 1601, 1067, 711. -/
theorem g2r2_stand :
    3 * 1201 + 1 = 4 * 901 ∧ 3 * 1601 + 1 = 4 * 1201 ∧
    3 * 1067 + 1 = 2 * 1601 ∧ 3 * 711 + 1 = 2 * 1067 := by
  decide

/-- Page 2. For a return to 901 the cleared difference is 3^4 * (901 - 711) = 3^4 * 2 * 95. -/
theorem g2r2_cleared_difference : 3 ^ 4 * (901 - 711) = (3 ^ 4) * 2 * 95 := by
  decide

/-- Page 2. The real input 1067 = 11 * 97, while the remaining factor 95 = 5 * 19. -/
theorem remaining_factor_disagrees : 1067 = 11 * 97 ∧ 95 = 5 * 19 ∧ 1067 ≠ 95 := by
  decide

/-- Page 2. The vine 711 plants 2845, not 901. -/
theorem vine_711_plants_2845 : 4 * 711 + 1 = 2845 ∧ 2845 ≠ 901 := by
  decide

/-- Page 4. Modulo 35, four green multipliers give 1: (4/3)^4 = 256/81, and 256 ≡ 81. -/
theorem four_greens_identity_mod_35 : 256 % 35 = 81 % 35 := by
  decide

/-- Page 4. Modulo 35, six red multipliers give 1: (2/3)^6 = 64/729, and 64 ≡ 729. -/
theorem six_reds_identity_mod_35 : 729 % 35 = 64 % 35 := by
  decide

/-- Page 4. The pair multiplier 8/9 is -3 modulo 35, and (-3)^12 ≡ 1, 4 (-3)^2 ≡ 1. -/
theorem pair_multiplier_mod_35 : (8 + 3 * 9) % 35 = 0 ∧ (3 ^ 12) % 35 = 1 ∧ (4 * 9) % 35 = 1 := by
  decide

/-- Page 4. Labels of four greens starting at 21: 21, 15, 7, 8, 21.
A green sends z to 4 (z - 1) / 3, written 3 * next + 4 = 4 * z. -/
theorem green_label_run :
    (3 * 15 + 4) % 35 = (4 * 21) % 35 ∧ (3 * 7 + 4) % 35 = (4 * 15) % 35 ∧
    (3 * 8 + 4) % 35 = (4 * 7) % 35 ∧ (3 * 21 + 4) % 35 = (4 * 8) % 35 := by
  decide

/-- Page 4. Labels of six reds starting at 21: 21, 25, 16, 10, 6, 15, 21.
A red sends z to 2 (z - 1) / 3, written 3 * next + 2 = 2 * z, modulo 35. -/
theorem red_label_run :
    (3 * 25 + 2) % 35 = (2 * 21) % 35 ∧ (3 * 16 + 2) % 35 = (2 * 25) % 35 ∧
    (3 * 10 + 2) % 35 = (2 * 16) % 35 ∧ (3 * 6 + 2) % 35 = (2 * 10) % 35 ∧
    (3 * 15 + 2) % 35 = (2 * 6) % 35 ∧ (3 * 21 + 2) % 35 = (2 * 15) % 35 := by
  decide

/-- Page 4. None of the labels 21, 15, 7, 8, 25, 16, 10, 6 is zero modulo 35. -/
theorem labels_nonzero_mod_35 :
    21 % 35 ≠ 0 ∧ 15 % 35 ≠ 0 ∧ 7 % 35 ≠ 0 ∧ 8 % 35 ≠ 0 ∧
    25 % 35 ≠ 0 ∧ 16 % 35 ≠ 0 ∧ 10 % 35 ≠ 0 ∧ 6 % 35 ≠ 0 := by
  decide

/-- The large example: 2,498 segments, and the planted seed differs by 3,125 modulo 15,625. -/
theorem large_example_shift : 5 * 625 = 3125 ∧ 25 * 625 = 15625 ∧ 3125 % 15625 ≠ 0 := by
  decide

/-- Hidden section: 15 greens and 18 reds have 33 shoots, and the number of orders is
binomial(33, 15) = 1,037,158,320. Written as the product form. -/
theorem hidden_order_count : (fact 33) = 1037158320 * fact 15 * fact 18 := by
  decide

/-- The grouped example has binomial(43, 21) = 1,052,049,481,860 arrangements, over one trillion. -/
theorem grouped_order_count : (fact 43) = 1052049481860 * fact 21 * fact 22 := by
  decide

/-- A red uses one doubling and a green uses two, so neither uses exactly three. -/
theorem three_doublings_impossible : (1 : Nat) ≠ 3 ∧ (2 : Nat) ≠ 3 := by
  decide

/-- The denominator of the hidden example factors as 19 * 29 * 17,021 * 44,835,377,399. -/
theorem hidden_denominator_factors :
    2 ^ 65 - 3 ^ 41 = 19 * 29 * 17021 * 44835377399 := by
  decide

end LeanStructural
