set_option maxHeartbeats 400000

/-!
  Displayed nurse connections, arm lengths, and repeated row progressions.
-/

namespace LevelGapProgressions

theorem arm_sum_and_twice_target (nurseArm targetArm : Nat) :
    (nurseArm + targetArm) + 2 * targetArm = nurseArm + 3 * targetArm := by
  omega

theorem gap_plus_twice_target (nurseArm targetArm : Nat) (h : targetArm ≤ nurseArm) :
    (nurseArm - targetArm) + 2 * targetArm = nurseArm + targetArm := by
  omega

theorem displayed_501_spans :
    35 + 1 = 36 ∧ 1 + 3 = 4 ∧ 1 + 1 = 2 ∧
    5 + 34 = 39 ∧ 41 = 39 + 2 ∧ 39 = 39 := by
  decide

theorem collar_forks :
    (3 * 31 + 1) / 2 = 47 ∧ (3 * 125 + 1) / 2 = 188 ∧ 188 / 4 = 47 ∧
    (3 * 15 + 1) / 2 = 23 := by
  decide

theorem tie_at_cutoff_eighty_five :
    24 * 67 - 3 = 1605 ∧ 2 + 1 = 3 ∧ 3 + 0 = 3 := by
  decide

theorem reach_three_counts :
    29 + 2 = 31 := by
  decide

theorem expensive_contact :
    4 + 25 = 29 ∧ 11 = 11 := by
  decide

theorem middle_progression (k : Nat) :
    5152 + 32768 * k = (5151 + 32768 * k) + 1 ∧
    24 * 5152 - 3 = 123645 ∧
    4 * 5152 - 1 = 20607 ∧
    6 * 5152 - 1 = 30911 := by
  omega

theorem middle_strides :
    2 ^ 15 = 32768 ∧ 2 * 3 ^ 10 = 118098 := by
  decide

theorem first_progression_base :
    81 + 144 = 225 ∧ 71 + 128 = 199 ∧ 91 + 162 = 253 := by
  decide

theorem third_progression_base :
    61 + 216 = 277 ∧ 71 + 256 = 327 ∧ 137 + 486 = 623 := by
  decide

theorem opposite_rows :
    24 * 1144 - 3 = 27453 ∧ 24 * 1288 - 3 = 30909 ∧
    1144 % 8 = 0 ∧ 1288 % 8 = 0 ∧
    (1144 - 1) % 9 = 0 ∧ (1288 - 1) % 9 = 0 := by
  decide

theorem opposite_arms :
    4 + 24 = 28 ∧ 24 - 4 = 20 ∧ 23 + 0 = 23 := by
  decide

theorem shared_digit_rows :
    928 % 36 = 28 ∧ 964 % 36 = 28 ∧ 1144 % 36 = 28 ∧
    24 * 928 - 3 = 22269 ∧ 24 * 964 - 3 = 23133 := by
  decide

theorem certificate_count_digits :
    6250848 + 4300606 = 10551454 := by
  decide

end LevelGapProgressions
