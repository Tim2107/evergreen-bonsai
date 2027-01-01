set_option exponentiation.threshold 2000000
set_option maxRecDepth 4000000

/-
  Shared factors across plantings.

  Pure natural numbers. Routes are read in travel order.
  A red shoot contributes one doubling, a green shoot two, and a planting two.
  The route map is (doublingNumerator * seed - loss) / shootDenominator.
-/

namespace PlantingHorizonFactors

/-- One step of the route map, recorded as (numerator, denominator, loss). -/
def stepRed (U V B : Nat) : Nat × Nat × Nat := (2 * U, 3 * V, 2 * B + V)
def stepGreen (U V B : Nat) : Nat × Nat × Nat := (4 * U, 3 * V, 4 * B + V)
def stepPlant (U V B : Nat) : Nat × Nat × Nat := (4 * U, V, 4 * B - V)

def routeShortCollar : Nat × Nat × Nat := (16, 9, 11)
def routeLongCollar : Nat × Nat × Nat := (16384, 59049, 249179)

/-- Order comparison of a reference route A and a route J. -/
def orderComparison (UA VA BA UJ VJ BJ : Nat) : Int :=
  ((UA : Int) - VA) * BJ - ((UJ : Int) - VJ) * BA

theorem short_collar_data : routeShortCollar = (16, 9, 11) := rfl
theorem long_collar_data : routeLongCollar = (16384, 59049, 249179) := rfl

theorem collar_order_comparison :
    orderComparison 16 9 11 16384 59049 249179 = 2213568 := by
  decide

theorem collar_order_comparison_factors :
    (2213568 : Nat) = 2 ^ 6 * 3 ^ 4 * 7 * 61 := by
  decide

theorem earlier_and_later_losses_differ : (225851 : Nat) ≠ 284171 := by decide

/-- Coordinate multiplier of 36 modulo 61 has order 30. -/
theorem thirty_six_order_divides :
    (36 : Nat) ^ 30 % 61 = 1 := by decide

theorem thirty_six_pow_fifteen : (36 : Nat) ^ 15 % 61 = 60 := by decide
theorem thirty_six_pow_ten : (36 : Nat) ^ 10 % 61 = 47 := by decide
theorem thirty_six_pow_six : (36 : Nat) ^ 6 % 61 = 20 := by decide
theorem fifty_six_is_thirty_six_pow_eight : (36 : Nat) ^ 8 % 61 = 56 := by decide

theorem two_pow_thirty_mod_sixty_one : (2 : Nat) ^ 30 % 61 = 60 := by decide
theorem three_pow_thirty_mod_sixty_one : (3 : Nat) ^ 30 % 61 = 1 := by decide
theorem neg_one_pow_thirty_mod_sixty_one : (60 : Nat) ^ 30 % 61 = 1 := by decide
theorem twenty_nine_pow_thirty_mod_sixty_one : (29 : Nat) ^ 30 % 61 = 60 := by decide

/-- No power of 36 cancels the earlier shift against 29 times another power. -/
def cancellationAt (i : Nat) : Bool :=
  ((36 : Nat) ^ i + 29) % 61 == 0 || (29 * (36 : Nat) ^ i + 1) % 61 == 0

theorem no_opposite_cancellation :
    (List.range 30).all (fun i => !cancellationAt i) = true := by
  decide

theorem example_short_count :
    (5 * 103 + 3) % 7 = 0 ∧ (8 * 103 + 46) % 30 = 0 := by
  decide

theorem example_short_count_values :
    5 * 103 + 3 = 518 ∧ 8 * 103 + 46 = 870 := by
  decide

theorem example_growth : (3 : Nat) ^ 666 < 2 ^ 1056 := by
  decide

/-- Dynamic modulus for a green period of fourteen. -/
def horizonFourteen : Nat := 4 ^ 14 - 3 ^ 14

theorem horizon_fourteen_value : horizonFourteen = 263652487 := by
  decide

theorem horizon_fourteen_factors :
    horizonFourteen = 49 * 379 * 14197 := by
  decide

theorem forty_nine_is_seven_squared : (49 : Nat) = 7 ^ 2 := by decide

/-- Shift of the transferred route, modulo a modulus whose inverse of 3 is known.
    The shift is 4 * (1 - g^s), with g = 4/3. -/
def transferShift (modulus invThree s : Nat) : Nat :=
  let g := (4 * invThree) % modulus
  (4 * (1 + modulus - (g ^ s) % modulus)) % modulus

theorem shift_two_mod_horizon :
    transferShift horizonFourteen 175768325 2 = 117178880 := by decide
theorem shift_four_mod_horizon :
    transferShift horizonFourteen 175768325 4 = 179023285 := by decide
theorem shift_eight_mod_horizon :
    transferShift horizonFourteen 175768325 8 = 106851353 := by decide

theorem shift_two_mod_forty_nine :
    transferShift horizonFourteen 175768325 2 % 49 = 35 := by decide
theorem shift_four_mod_forty_nine :
    transferShift horizonFourteen 175768325 4 % 49 = 21 := by decide
theorem shift_eight_mod_forty_nine :
    transferShift horizonFourteen 175768325 8 % 49 = 42 := by decide

theorem shifts_cancel_mod_forty_nine :
    (35 + 21 + 42) % 49 = 0 := by decide

theorem shift_two_mod_three_seventy_nine :
    transferShift horizonFourteen 175768325 2 % 379 = 39 := by decide
theorem shift_four_mod_three_seventy_nine :
    transferShift horizonFourteen 175768325 4 % 379 = 361 := by decide
theorem shift_eight_mod_three_seventy_nine :
    transferShift horizonFourteen 175768325 8 % 379 = 262 := by decide

theorem shifts_sum_mod_three_seventy_nine :
    (39 + 361 + 262) % 379 = 283 := by decide

theorem combined_shift_mod_horizon :
    (117178880 + 179023285 + 106851353) % horizonFourteen = 139401031 := by
  decide

theorem combined_shift_nonzero_mod_three_seventy_nine :
    (283 : Nat) ≠ 0 := by decide

/-- Two-gap split: a positive multiple of 4^a plus a positive multiple of 3^b. -/
theorem two_gap_split
    (count left right a b : Nat)
    (hsum : count = left + right)
    (hleft : 0 < left) (hright : 0 < right)
    (hfour : 4 ^ a ∣ left) (hthree : 3 ^ b ∣ right) :
    ∃ u v, 1 ≤ u ∧ 1 ≤ v ∧ count = 4 ^ a * u + 3 ^ b * v := by
  rcases hfour with ⟨u, hu⟩
  rcases hthree with ⟨v, hv⟩
  refine ⟨u, v, ?_, ?_, ?_⟩
  · cases u with
    | zero =>
      rw [hu] at hleft
      exact absurd hleft (by simp)
    | succ u => exact Nat.succ_le_succ (Nat.zero_le u)
  · cases v with
    | zero =>
      rw [hv] at hright
      exact absurd hright (by simp)
    | succ v => exact Nat.succ_le_succ (Nat.zero_le v)
  · rw [hsum, hu, hv]

theorem gap_powers : (4 : Nat) ^ 2 = 16 ∧ (3 : Nat) ^ 6 = 729 := by
  decide

theorem smallest_two_gap_count : 16 + 729 = 745 := by decide

theorem below_seven_forty_five_not_split (count : Nat) (h : count < 745) :
    ¬ ∃ u v, 1 ≤ u ∧ 1 ≤ v ∧ count = 16 * u + 729 * v := by
  intro ⟨u, v, hu, hv, heq⟩
  have hu1 : 16 ≤ 16 * u := Nat.le_mul_of_pos_right 16 hu
  have hv1 : 729 ≤ 729 * v := Nat.le_mul_of_pos_right 729 hv
  omega

theorem twenty_five_split : 25 = 16 * 1 + 9 * 1 := by decide

theorem nine_and_sixteen :
    9 * 2 + 16 * 12 = 210 := by decide

/-- Page 1 maps. -/
theorem vine_tip_map : (4096 : Nat) = 2 ^ 12 ∧ (729 : Nat) = 3 ^ 6 := by decide
theorem neck_map : (256 : Nat) = 2 ^ 8 ∧ (81 : Nat) = 3 ^ 4 := by decide
theorem collar_map : (8192 : Nat) = 2 ^ 13 ∧ (6561 : Nat) = 3 ^ 8 := by decide

theorem vine_tip_seeds :
    (45696997 : Nat) = (4096 * 8133085 - 5347) / 729 := by decide
theorem neck_seeds :
    (127973 : Nat) = (256 * 40493 - 395) / 81 := by decide
theorem collar_seeds :
    (4455886373 : Nat) = (8192 * 3568734197 - 48571) / 6561 := by decide

theorem vine_tip_remainders :
    8133085 % 7 = 2 ∧ 45696997 % 7 = 3 := by decide
theorem neck_remainders :
    40493 % 7 = 5 ∧ 127973 % 7 = 6 := by decide
theorem collar_remainders :
    3568734197 % 7 = 0 ∧ 4455886373 % 7 = 1 := by decide

theorem cross_limb_example :
    (40102953379285003813 : Nat) > 1808710606832383045 := by decide

/-- Close multiplier example. -/
theorem close_multiplier_bounds :
    (3 : Nat) ^ 664552 < 2 ^ 1053290 ∧
    2 ^ 1053290 * 5000 < 5001 * 3 ^ 664552 := by
  decide

theorem colour_powers_sum : 5 + 5 + 1 + 11 + 8 = 30 := by decide

/-- Whole-lap modulus for ten shoots. -/
def lapModulus : Nat := 4 ^ 10 - 3 ^ 10

theorem lap_modulus_value : lapModulus = 989527 := by decide

theorem three_route_shift :
    (649023943045 - 36548819365) % lapModulus = 460341 := by decide

theorem three_route_reds : (6 : Nat) = 2 * 3 := by decide

theorem insertion_green_period :
    (4 : Nat) ^ 10 % lapModulus = 3 ^ 10 % lapModulus := by decide

/-- A red run of length 1260 is the identity modulo the lap modulus
    when 2/3 raised to 1260 is 1. -/
theorem insertion_red_period :
    (2 * 659685) ^ 1260 % lapModulus = 1 := by
  decide

theorem twenty_five_limb_totals :
    9 * 28 + 16 * 28 = 700 ∧ 9 * 56 + 16 * 56 = 1400 := by
  decide

theorem example_route_count_divisor :
    (4 ^ 5 - 3 ^ 5) / (4 ^ 1 - 3 ^ 1) = 781 := by decide

end PlantingHorizonFactors
