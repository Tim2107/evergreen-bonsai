set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

/-!
  Direct arrivals from above, the planted crest route, and lower members
  that supply several arrivals.
-/

namespace ReachInductionCounts

def shortcut (x : Nat) : Nat :=
  if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def shortcutN : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => shortcutN n (shortcut x)

theorem blind_bud_of_supplier (u : Nat) (hu : 1 ≤ u) :
    4 * (6 * u - 1) + 1 = 24 * u - 3 := by
  omega

theorem arrival_of_supplier (u : Nat) (hu : 1 ≤ u) :
    3 * (4 * u - 1) + 1 = 2 * (6 * u - 1) := by
  omega

theorem displayed_seven :
    (4 * 15 - 1 = 59 ∧ 6 * 15 - 1 = 89 ∧ 24 * 15 - 3 = 357) ∧
    (4 * 16 - 1 = 63 ∧ 6 * 16 - 1 = 95 ∧ 24 * 16 - 3 = 381) ∧
    (4 * 17 - 1 = 67 ∧ 6 * 17 - 1 = 101 ∧ 24 * 17 - 3 = 405) ∧
    (4 * 18 - 1 = 71 ∧ 6 * 18 - 1 = 107 ∧ 24 * 18 - 3 = 429) ∧
    (4 * 19 - 1 = 75 ∧ 6 * 19 - 1 = 113 ∧ 24 * 19 - 3 = 453) ∧
    (4 * 20 - 1 = 79 ∧ 6 * 20 - 1 = 119 ∧ 24 * 20 - 3 = 477) ∧
    (4 * 21 - 1 = 83 ∧ 6 * 21 - 1 = 125 ∧ 24 * 21 - 3 = 501) := by
  decide

theorem seven_indices :
    21 / 3 = 7 ∧ (2 * 21) / 3 = 14 := by
  decide

theorem reach_two_start : (4 ^ 3 - 1) / 3 = 21 ∧ 4 * 21 = 84 := by
  decide

theorem worked_path_from_nineteen :
    (3 * 19 + 1) / 2 = 29 ∧ (3 * 29 + 1) / 8 = 11 ∧ (3 * 11 + 1) / 2 = 17 ∧
    (3 * 17 + 1) / 4 = 13 ∧ (3 * 13 + 1) / 8 = 5 ∧ (3 * 5 + 1) / 16 = 1 := by
  decide

theorem nineteen_to_supplier :
    16 * 19 = 304 ∧ (304 - 1) / 3 = 101 := by
  decide

theorem inverse_from_supplier :
    (2 * 101 - 1) / 3 = 67 ∧ (4 * 67 - 1) / 3 = 89 ∧ (2 * 89 - 1) / 3 = 59 := by
  decide

theorem pair_family (t : Nat) :
    16 * (19 + 81 * t) - 1 = 3 * (101 + 432 * t) ∧
    2 * (101 + 432 * t) - 1 = 3 * (67 + 288 * t) ∧
    4 * (67 + 288 * t) - 1 = 3 * (89 + 384 * t) ∧
    2 * (89 + 384 * t) - 1 = 3 * (59 + 256 * t) := by
  omega

theorem pair_cutoff_sample :
    19 + 81 * 6 = 505 ∧ 22 + 96 * 6 = 598 ∧
    101 + 432 * 6 = 2693 ∧ 4 * 505 = 2020 := by
  decide

theorem sharper_pair_bound :
    505 ≤ 19 + 81 * 6 ∧ 99 + 81 * 6 ≤ 22 + 96 * 6 := by
  decide

theorem crest_planting (p y : Nat) (hy : 3 * p + 1 = 4 * y) :
    4 * y + 1 = 3 * p + 2 ∧
    2 * (3 * p + 2) - 1 = 3 * (2 * p + 1) ∧
    2 * (2 * p + 1) - 1 = 4 * p + 1 := by
  omega

theorem third_red_on_planted_crest (p : Nat) :
    2 * (4 * p + 1) = 8 * p + 2 ∧ 8 * p + 2 - 3 = 8 * p - 1 := by
  omega

theorem first_green_after_crest (p : Nat) :
    8 * p + 56 = 8 * (p + 7) := by
  omega

theorem largest_crest_bounds :
    32 * 11 - 37 = 315 ∧ 27 * 11 = 297 ∧
    81 - 7 = 74 ∧ 13 * 74 = 962 ∧ 557 < 962 ∧
    729 - 7 = 722 := by
  decide

theorem three_greens_bound :
    128 * 3 = 384 ∧ 81 * 4 = 324 := by
  decide

theorem transition_coefficients :
    (8, 7, 9) = (8, 7, 9) ∧ (32, 37, 27) = (32, 37, 27) ∧
    (128, 175, 81) = (128, 175, 81) := by
  decide

theorem six_apart_constants :
    24406759159 - 3486052753 = 20920706406 ∧
    6 * 3 ^ 20 = 20920706406 ∧
    2 ^ 32 = 4294967296 := by
  decide

theorem omitted_green_bound :
    (3 * 722 + 1) / 4 + 6 = 547 ∧ 547 < 722 := by
  decide

theorem planted_twice (u : Nat) (hu : 9 ≤ u) (h : u % 16 = 9) :
    16 * (3 * (u - 1) / 8) + 5 = 6 * u - 1 := by
  omega

theorem five_reds (u : Nat) (h : u % 81 = 0) (hu : 81 ≤ u) :
    64 * u / 81 - 1 + 1 = 64 * u / 81 := by
  omega

theorem third_test_identity (u : Nat) (hu : 1 ≤ u) :
    3 * (6 * u - 1) + 1 = 2 * (9 * u - 1) := by
  omega

theorem height_factor :
    1048576 < 64 * 19683 := by
  decide

theorem ancestry_sample :
    4 ^ 3 - 1 = 63 ∧ 2 * 3 ^ 5 - 1 = 485 := by
  decide

theorem trunk_boundary_two_higher :
    16 * 21 + 5 = 341 ∧ (4 ^ 5 - 1) / 3 = 341 := by
  decide

theorem sufficient_cutoffs :
    36 ^ 1 + 1 = 37 ∧
    36 ^ 2 + 1 = 1297 ∧
    36 ^ 3 + 1 = 46657 ∧
    36 ^ 4 + 1 = 1679617 ∧
    36 ^ 5 + 1 = 60466177 := by
  decide

theorem reach_eight_example :
    (4 ^ 9 - 1) / 3 = 87381 ∧
    84934753 / 1024 = 82944 ∧
    83287 % 729 = 181 ∧
    (16 * 83287 - 1) / 3 = 444197 ∧
    (2 * 444197 - 1) / 3 = 296131 := by
  decide

theorem reach_eight_arrivals :
    (87381 + 2) / 3 = 29127 := by
  decide

theorem six_starts :
    83287 + 729 = 84016 ∧
    84016 + 729 = 84745 ∧
    84745 + 729 = 85474 ∧
    85474 + 729 = 86203 ∧
    86203 + 729 = 86932 ∧
    86932 ≤ 87381 ∧ 86932 + 729 > 87381 := by
  decide

theorem ratio_modulus :
    16 * 9 = 144 ∧ 4 * 36 = 144 := by
  decide

theorem shared_member_twenty_three :
    3 * 15 + 1 = 2 * 23 := by
  decide

theorem contacts_reach_two :
    30 + 1 + 1 = 32 := by
  decide

end ReachInductionCounts
