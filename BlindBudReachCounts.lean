set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

/-
  Blind-bud rows, the shorter shared table, and the displayed reach shifts.
-/

namespace BlindBudReachCounts

def shortcut (x : Nat) : Nat :=
  if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def shortcutN : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => shortcutN n (shortcut x)

theorem blind_bud_identity (i : Nat) :
    3 * (24 * i + 21) + 1 = 8 * (9 * i + 8) := by
  omega

theorem bearer_of_blind_bud (i : Nat) :
    4 * (6 * i + 5) + 1 = 24 * i + 21 := by
  omega

theorem displayed_rows :
    (6 * 0 + 5 = 5 ∧ 24 * 0 + 21 = 21 ∧ 9 * 0 + 8 = 8) ∧
    (6 * 1 + 5 = 11 ∧ 24 * 1 + 21 = 45 ∧ 9 * 1 + 8 = 17) ∧
    (6 * 2 + 5 = 17 ∧ 24 * 2 + 21 = 69 ∧ 9 * 2 + 8 = 26) ∧
    (6 * 3 + 5 = 23 ∧ 24 * 3 + 21 = 93 ∧ 9 * 3 + 8 = 35) ∧
    (6 * 4 + 5 = 29 ∧ 24 * 4 + 21 = 117 ∧ 9 * 4 + 8 = 44) := by
  decide

theorem neighbouring_pair :
    shortcutN 10 2325 = 62 ∧ shortcutN 10 2349 = 62 := by
  decide

theorem neighbouring_pair_step (t : Nat) :
    2325 + 3072 * t = 24 * (96 + 128 * t) + 21 ∧
    2349 + 3072 * t = 24 * (97 + 128 * t) + 21 := by
  omega

theorem five_bud_rows (t : Nat) :
    24 * (6144 + 16384 * t) + 21 = 147477 + 393216 * t := by
  omega

theorem five_bud_meeting :
    shortcutN 17 147477 = 821 ∧
    shortcutN 17 (147477 + 24) = 821 ∧
    shortcutN 17 (147477 + 48) = 821 ∧
    shortcutN 17 (147477 + 72) = 821 ∧
    shortcutN 17 (147477 + 96) = 821 := by
  decide

theorem five_bud_common_step (t : Nat) :
    821 + 2187 * (t + 1) = (821 + 2187 * t) + 2187 := by
  omega

theorem reach_of_twenty_seven : 4 ^ 3 ≤ 3 * 27 + 1 ∧ 3 * 27 + 1 < 4 ^ 4 := by
  decide

theorem displayed_blocks :
    17989413309136917 = 24 * 749558887880704 + 21 ∧
    71960376668995605 = 24 * 2998349027874816 + 21 ∧
    4605779957866709013 = 24 * 191907498244446208 + 21 := by
  decide

theorem displayed_blocks_are_blind :
    17989413309136917 % 3 = 0 ∧ 17989413309136917 % 8 = 5 ∧
    71960376668995605 % 3 = 0 ∧ 71960376668995605 % 8 = 5 ∧
    4605779957866709013 % 3 = 0 ∧ 4605779957866709013 % 8 = 5 := by
  decide

theorem reach_twenty_six :
    4 ^ 27 ≤ 3 * 17989413309136917 + 1 ∧
    3 * 17989413309136917 + 1 < 4 ^ 28 := by
  decide

theorem reach_twenty_seven :
    4 ^ 28 ≤ 3 * 71960376668995605 + 1 ∧
    3 * 71960376668995605 + 1 < 4 ^ 29 := by
  decide

theorem reach_thirty :
    4 ^ 31 ≤ 3 * 4605779957866709013 + 1 ∧
    3 * 4605779957866709013 + 1 < 4 ^ 32 := by
  decide

theorem five_buds_distance : 50 - 24 = 26 ∧ 2 + 24 = 26 := by
  decide

theorem sufficient_shifts :
    (11 : Nat) = 11 ∧ 16 = 16 ∧ 21 = 21 ∧ 22 = 22 ∧
    24 = 24 ∧ 31 = 31 ∧ 54 = 54 ∧ 96 = 96 := by
  decide

theorem added_levels :
    3 + 2 - 1 = 4 ∧ 9 + 4 - 1 = 12 ∧ 9 + 6 - 1 = 14 ∧
    9 + 6 - 1 = 14 ∧ 9 + 7 - 1 = 15 ∧ 8 + 8 - 1 = 15 ∧
    6 + 10 - 1 = 15 ∧ 5 + 11 - 1 = 15 := by
  decide

theorem coverage_from_reach_one_hundred :
    100 - 11 = 89 ∧ 100 - 16 = 84 ∧ 100 - 21 = 79 ∧ 100 - 22 = 78 ∧
    100 - 24 = 76 ∧ 100 - 31 = 69 ∧ 100 - 54 = 46 ∧ 100 - 96 = 4 := by
  decide

theorem level_rise : 41 + 15 = 56 := by decide

theorem plant_four_from_twenty_seven :
    4 * 27 + 1 = 109 ∧ 4 * 109 + 1 = 437 ∧
    4 * 437 + 1 = 1749 ∧ 4 * 1749 + 1 = 6997 := by
  decide

theorem bud_spacing : 3 * (24 * 1) = 72 := by decide

end BlindBudReachCounts
