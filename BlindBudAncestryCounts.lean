set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

/-!
  Supplier families of blind buds, the collar at 31, later-sister rows,
  and the spacing of paired routes.
-/

namespace BlindBudAncestryCounts

theorem red_supplier_family (t : Nat) :
    4 * (12 * t + 11) + 1 = 48 * t + 45 ∧ (48 * t + 45) % 24 = 21 := by
  omega

theorem seed_supplier_family (t : Nat) :
    4 * (24 * t + 5) + 1 = 96 * t + 21 ∧ (96 * t + 21) % 24 = 21 := by
  omega

theorem green_supplier_family (t : Nat) :
    4 * (24 * t + 17) + 1 = 96 * t + 69 ∧ (96 * t + 69) % 24 = 21 := by
  omega

theorem supplier_families_cover (u : Nat) (hu : 2 ≤ u) :
    (u % 2 = 0 ∧ 24 * u - 3 = 48 * (u / 2 - 1) + 45) ∨
    (u % 4 = 1 ∧ 24 * u - 3 = 96 * (u / 4) + 21) ∨
    (u % 4 = 3 ∧ 24 * u - 3 = 96 * (u / 4) + 69) := by
  omega

theorem collar_plantings :
    4 * 31 + 1 = 125 ∧ 4 * 125 + 1 = 501 ∧ 24 * 21 - 3 = 501 := by
  decide

theorem collar_path :
    (4 * 31 - 1) / 3 = 41 ∧ (2 * 41 - 1) / 3 = 27 := by
  decide

theorem collar_parents :
    (3 * 31 + 1) / 2 = 47 ∧ (3 * 125 + 1) / 2 = 188 ∧ 188 / 4 = 47 ∧
    (3 * 501 + 1) / 2 = 752 ∧ 752 / 16 = 47 := by
  decide

theorem collar_family (t : Nat) :
    4 * (31 + 54 * t) + 1 = 125 + 216 * t ∧
    4 * (125 + 216 * t) + 1 = 501 + 864 * t ∧
    (4 * (31 + 54 * t) - 1) / 3 = 41 + 72 * t := by
  omega

theorem earlier_sister (u : Nat) (hu : 1 ≤ u) (h : u % 4 = 1) :
    2 * ((3 * u - 1) / 2) + 1 = 3 * u ∧
    4 * ((3 * u - 1) / 2) + 1 = 6 * u - 1 := by
  omega

theorem collar_vine_samples :
    9 * 39 + 9 ≤ 8 * 45 ∧ 9 * 111 + 9 ≤ 8 * 189 ∧ 9 * 159 + 9 ≤ 8 * 405 := by
  decide

theorem single_red_windows :
    27 + 48 * 8 = 411 ∧ 31 + 54 * 7 = 409 ∧
    27 + 48 * 9 = 459 ∧ 31 + 54 * 8 = 463 := by
  decide

theorem later_sister_rows (t : Nat) :
    128 * (74734 + 177147 * t) - 14 = 177147 * (54 + 128 * t) ∧
    ((128 * (74734 + 177147 * t) - 14) / 177147) * 2048 - 1 = 110591 + 262144 * t := by
  omega

theorem later_sister_example :
    24 * 74734 - 3 = 1793613 ∧ 3 ^ 11 = 177147 ∧ 2 ^ 18 = 262144 := by
  decide

theorem twelve_level_bound :
    1240029 < 152 * 8192 ∧ 3 ^ 11 * 7 < 152 * (2 ^ 11) * 4 := by
  decide

theorem spacing_formula_sample :
    2 ^ 3 * 3 ^ (0) = 8 ∧ 2 ^ 3 = 8 := by
  decide

theorem collar_spacing_family (t : Nat) :
    6 * (21 + 24 * t) - 1 = 125 + 144 * t ∧
    27 + 32 * t = 27 + 32 * t := by
  omega

theorem seven_rows :
    24 * 15 - 3 = 357 ∧ 24 * 16 - 3 = 381 ∧ 24 * 17 - 3 = 405 ∧
    24 * 18 - 3 = 429 ∧ 24 * 19 - 3 = 453 ∧ 24 * 20 - 3 = 477 ∧
    24 * 21 - 3 = 501 := by
  decide

theorem old_levels :
    (3 * 15 + 1) / 2 = 23 ∧ (3 * 27 + 1) / 2 = 41 ∧ (3 * 41 + 1) / 2 = 62 ∧ 62 / 2 = 31 := by
  decide

theorem gap_growth :
    12 < 16 ∧ 16 < 18 ∧ 18 < 19 ∧ 19 < 21 ∧ 21 < 23 ∧ 23 < 26 ∧ 26 < 28 := by
  decide

theorem two_reds_after_green (u : Nat) (h : u % 36 = 9) (_hu : 9 ≤ u) :
    9 * (8 * u / 9 - 1) + 9 = 8 * u := by
  omega

end BlindBudAncestryCounts
