set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

/-
  Final-run identities for a tripled vine, profile progressions,
  and the displayed meeting examples.
-/

namespace VineTransferCounts

def shortcut (x : Nat) : Nat :=
  if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def shortcutN : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => shortcutN n (shortcut x)

theorem blind_bud_two_steps (b : Nat) :
    shortcut (shortcut (3 * (4 * b + 1))) = 27 * b + 8 := by
  have h1 : 3 * (4 * b + 1) = 12 * b + 3 := by omega
  have hodd : (12 * b + 3) % 2 = 1 := by omega
  have hs : shortcut (12 * b + 3) = 18 * b + 5 := by
    unfold shortcut
    rw [ite_eq_right (by omega)]
    omega
  have hodd2 : (18 * b + 5) % 2 = 1 := by omega
  have hs2 : shortcut (18 * b + 5) = 27 * b + 8 := by
    unfold shortcut
    rw [ite_eq_right (by omega)]
    omega
  rw [h1, hs, hs2]

theorem one_final_red (s : Nat) (h : 3 ∣ 2 * s - 1) :
    3 * ((2 * s - 1) / 3) = 2 * s - 1 := by
  exact Nat.mul_div_cancel' h

theorem one_final_green (s : Nat) (h : 3 ∣ 4 * s - 1) :
    3 * ((4 * s - 1) / 3) = 4 * s - 1 := by
  exact Nat.mul_div_cancel' h

theorem two_red_formula (s : Nat) (h : 9 ∣ 4 * s - 5) :
    3 * ((4 * s - 5) / 9) = (4 * s - 5) / 3 := by
  rcases h with ⟨t, ht⟩
  have e9 : (4 * s - 5) / 9 = t := by
    rw [ht]
    exact Nat.mul_div_cancel_left t (by decide)
  have e3 : (4 * s - 5) / 3 = 3 * t := by
    rw [ht, show 9 * t = 3 * (3 * t) by omega]
    exact Nat.mul_div_cancel_left (3 * t) (by decide)
  omega

theorem seed_start_difference (b : Nat) : (4 * b + 1) - 1 = 4 * b := by
  omega

theorem blind_example : 4 * 5 + 1 = 21 ∧ 3 * 21 = 63 ∧ 27 * 5 + 8 = 143 := by
  decide

theorem profile_blind : 21 + 24 * 0 = 21 ∧ 21 + 24 * 1 = 45 := by decide

theorem profile_one_red : 3 + 48 * 0 = 3 ∧ 3 + 48 * 1 = 51 := by decide

theorem profile_one_green : 9 + 96 * 0 = 9 ∧ 9 + 96 * 1 = 105 := by decide

theorem profile_green_two_reds :
    135 + 384 * 0 = 135 ∧ 135 + 384 * 6 = 2439 ∧ 3 * 2439 = 7317 := by
  decide

theorem displayed_meeting :
    shortcutN 11 2439 = 290 ∧ shortcutN 11 7317 = 290 := by
  decide

theorem displayed_progression (j : Nat) :
    135 + 384 * (6 + 16 * j) = 2439 + 6144 * j ∧
    3 * (2439 + 6144 * j) = 7317 + 18432 * j := by
  omega

theorem page_eight_example :
    shortcutN 5 87 = 74 ∧ shortcutN 5 261 = 74 := by
  decide

theorem filter_rows :
    135 + 384 * 19 = 7431 ∧ 135 + 384 * 54 = 20871 := by
  decide

theorem filter_meeting :
    shortcutN 11 20871 = 2477 ∧ shortcutN 11 (3 * 20871) = 2477 := by
  decide

theorem filter_spacing : 35 * 384 = 13440 ∧ 35 * 3 ^ 6 = 25515 := by
  decide

theorem sister_residues :
    (1 : Nat) % 35 = 1 ∧ 5 % 35 = 5 ∧ 21 % 35 = 21 ∧
    85 % 35 = 15 ∧ 341 % 35 = 26 ∧ 1365 % 35 = 0 ∧ 5461 % 35 = 1 := by
  decide

theorem joint_examples :
    (2 * 89 - 1) / 3 = 59 ∧ (2 * 59 - 1) / 3 = 39 ∧
    (2 * 377 - 1) / 3 = 251 ∧ (2 * 251 - 1) / 3 = 167 ∧
    (2 * 167 - 1) / 3 = 111 := by
  decide

theorem seed_example :
    4 * 13 + 1 = 53 ∧ (2 * 53 - 1) / 3 = 35 ∧
    (2 * 35 - 1) / 3 = 23 ∧ (2 * 23 - 1) / 3 = 15 := by
  decide

theorem ending_residues :
    (3 : Nat) % 24 = 3 ∧ 9 % 24 = 9 ∧ 15 % 24 = 15 ∧ 21 % 24 = 21 ∧
    3 % 8 = 3 ∧ 9 % 8 = 1 ∧ 15 % 8 = 7 ∧ 21 % 8 = 5 := by
  decide

theorem certificate_rows : 893 + 516 + 8770 + 450 = 10629 := by
  decide

theorem profile_step_delta (w : Nat) : 4 * 2 * 2 ^ w / 1 = 8 * 2 ^ w := by
  omega

theorem gap_bound_arithmetic (u b : Nat) (h : b * u < b) : u = 0 := by
  cases u with
  | zero => rfl
  | succ u =>
    have : b * 1 ≤ b * (u + 1) := Nat.mul_le_mul_left _ (by omega)
    omega

end VineTransferCounts
