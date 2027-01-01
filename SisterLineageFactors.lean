/-!
# SisterLineageFactors

Exact arithmetic for sister lineages, the observation horizon, the factors that
appear when the horizon grows, the open closing-sister test, opposite window
exceptions, and repeated rows.
-/

namespace LeanStructural
namespace SisterLineages

theorem sister_step_from_one : 4 * 1 + 1 = 5 ∧ 4 * 5 + 1 = 21 ∧ 4 * 21 + 1 = 85 := by decide

theorem sister_step_from_three : 4 * 3 + 1 = 13 ∧ 4 * 13 + 1 = 53 ∧ 4 * 53 + 1 = 213 := by decide

theorem shared_prime_thirteen : 533 = 13 * 41 := by decide

theorem shared_prime_five : 725 = 5 * 145 ∧ 85 = 5 * 17 := by decide

theorem odd_part_of_five : 3 * 5 + 1 = 2 ^ 4 * 1 := by decide

theorem odd_part_of_thirteen : 3 * 13 + 1 = 2 ^ 3 * 5 := by decide

theorem horizon_below_thousand : 3 ^ 2 ≥ 4 ∧ 3 ^ 1 < 4 := by decide

theorem horizon_below_million : 3 ^ 2 ≥ 9 := by decide

theorem horizon_below_two_64 : 3 ^ 4 ≥ 31 ∧ 3 ^ 3 < 31 := by decide

theorem horizon_below_power_hundred : 3 ^ 5 ≥ 165 ∧ 3 ^ 4 < 165 := by decide

theorem transported_factors :
    (4 ^ 3 - 1) / 3 ^ 2 = 7 ∧ (4 ^ 9 - 1) / 3 ^ 3 = 9709 ∧
    (4 ^ 27 - 1) / 3 ^ 4 = 222399981598543 := by decide

theorem successive_factors :
    9709 / 7 = 1387 ∧ 222399981598543 / 9709 = 22906579627 := by decide

theorem vine_reading_gap : 4971025 - 17 = 2 ^ 9 * 9709 := by decide

theorem vine_tip_route_integer : 2 ^ 12 + 3 * 9073 = 31315 ∧ 31315 = 5 * 6263 := by decide

theorem neck_route_integer : 2 ^ 12 + 3 * 12377 = 41227 := by decide

theorem collar_route_integer : 2 ^ 12 + 3 * 17333 = 56095 ∧ 56095 = 5 * 13 * 863 := by decide

theorem cross_route_integer :
    2 ^ 27 + 3 * 490631219 = 1606111385 ∧ 1606111385 = 5 * 15137 * 21221 := by decide

theorem cross_primes_one_mod_four :
    5 % 4 = 1 ∧ 15137 % 4 = 1 ∧ 21221 % 4 = 1 ∧ 3 ^ 18 % 4 = 1 := by decide

theorem neck_divisor_twos :
    1 + 3 ^ 9 = 19684 ∧ 19684 = 4 * 4921 ∧ 4921 % 2 = 1 ∧
    41227 + 3 ^ 9 = 60910 ∧ 60910 = 2 * 30455 ∧ 30455 % 2 = 1 := by decide

theorem vine_tip_most_twos :
    5 + 3 ^ 9 = 19688 ∧ 19688 = 8 * 2461 ∧ 2461 % 2 = 1 := by decide

theorem collar_most_twos :
    13 + 3 ^ 9 = 19696 ∧ 19696 = 16 * 1231 ∧ 1231 % 2 = 1 := by decide

theorem cross_most_twos :
    1 + 3 ^ 18 = 387420490 ∧ 387420490 = 2 * 193710245 ∧ 193710245 % 2 = 1 := by decide

theorem twos_below_requirement : 3 < 13 ∧ 2 < 13 ∧ 4 < 13 ∧ 1 < 28 := by decide

theorem opposite_collar_windows :
    1 + 1 + 2 = 4 ∧ 1 + 2 + 2 = 5 ∧ 2 + 2 + 1 = 5 ∧ 2 + 1 + 3 = 6 ∧
    1 + 3 + 1 = 5 ∧ 3 + 1 + 1 = 5 := by decide

theorem opposite_discrepancy : 6 - 5 = 5 - 4 := by decide

theorem repeated_row_losses :
    23 + 26 = 49 ∧ 23 + 8 = 31 ∧ 23 - 4 = 19 := by decide

theorem three_ggr_divisor : (32 ^ 3 - 27 ^ 3) / (32 - 27) = 2617 := by decide

theorem hundred_row_threshold : 11 * 72 = 8 * 99 := by decide

theorem ratio_bound : 3 ^ 8 < 2 ^ 8 * 3 ^ 3 := by decide

theorem collar_chain_step (j : Nat) (h : 9 ∣ 16 * j + 2) :
    9 * ((16 * j + 2) / 9) = 16 * j + 2 :=
  Nat.mul_div_cancel' h

theorem collar_chain_examples :
    (16 * 10 + 2) / 9 = 18 ∧ (16 * 64 + 2) / 9 = 114 ∧
    (16 * 3124 + 2) / 9 = 5554 ∧ (16 * 5554 + 2) / 9 = 9874 ∧
    (16 * 9874 + 2) / 9 = 17554 := by decide

theorem planting_multiplies_by_four (z : Nat) : 3 * (4 * z + 1) + 1 = 4 * (3 * z + 1) := by
  omega

theorem collar_stand_parents :
    Nat.gcd 469 1667 = 1 ∧ Nat.gcd 7499 13331 = 1 ∧
    Nat.gcd 46865 83315 = 5 ∧ Nat.gcd 2277605 4049075 = 5 ∧
    Nat.gcd 4049075 7198355 = 5 ∧ Nat.gcd 7198355 12797075 = 5 := by decide

theorem collar_stand_seeds :
    557 + 1944 * 1 = 2501 ∧ 557 + 1944 * 2 = 4445 ∧
    4 * 1111 + 1 = 4445 ∧ 4 * 8887 + 1 = 35549 ∧
    557 + 1944 * 18 = 35549 := by decide

theorem collar_at_thirty_one :
    2 ^ 11 + 3 * 7553 = 24707 ∧ 24707 = 31 * 797 ∧
    797 + 3 ^ 9 = 20480 ∧ 20480 = 2 ^ 12 * 5 ∧
    155 = 5 * 31 := by decide

theorem collar_at_thirty_one_path :
    (4 * 103 - 1) / 3 = 137 ∧ (2 * 137 - 1) / 3 = 91 ∧
    (4 * 91 - 1) / 3 = 121 ∧ (4 * 121 - 1) / 3 = 161 ∧
    (2 * 161 - 1) / 3 = 107 ∧ (2 * 107 - 1) / 3 = 71 ∧
    (2 * 71 - 1) / 3 = 47 ∧ (2 * 47 - 1) / 3 = 31 := by decide


end SisterLineages
end LeanStructural
