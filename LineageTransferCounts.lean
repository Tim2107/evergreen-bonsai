set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

/-
  Slot subdivision of a trunk reach, the two-red tripling identity,
  and the displayed neighbour formulas.
-/

namespace LineageTransferCounts

def boundary (k : Nat) : Nat := (4 ^ (k + 1) - 1) / 3

theorem four_pow_mod_three (k : Nat) : 4 ^ k % 3 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]

theorem three_dvd_boundary_num (k : Nat) : 3 ∣ 4 ^ (k + 1) - 1 := by
  have h := four_pow_mod_three (k + 1)
  have hp : 1 ≤ 4 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
  omega

theorem boundary_mul (k : Nat) : 3 * boundary k = 4 ^ (k + 1) - 1 :=
  Nat.mul_div_cancel' (three_dvd_boundary_num k)

theorem planting_moves_slot (k i : Nat) :
    4 * (boundary k + 2 * i) + 1 = boundary (k + 1) + 2 * (4 * i) := by
  have e1 := boundary_mul k
  have e2 := boundary_mul (k + 1)
  have hp : 4 ^ (k + 2) = 4 * 4 ^ (k + 1) := by
    rw [show k + 2 = (k + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have h1 : 1 ≤ 4 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
  have h2 : 1 ≤ 4 ^ (k + 2) := Nat.one_le_pow _ _ (by decide)
  omega

theorem reach_one_bounds : boundary 1 = 5 ∧ boundary 2 = 21 := by
  decide

theorem displayed_slots :
    (5 : Nat) = 5 ∧ 7 = 4 * 1 + 3 ∧ 9 = 4 * 1 + 5 ∧ 11 = 4 * 1 + 7 ∧
    13 = 4 * 3 + 1 ∧ 15 = 4 * 3 + 3 ∧ 17 = 4 * 3 + 5 ∧ 19 = 4 * 3 + 7 := by
  decide

def dropTwos : Nat → Nat → Nat
  | 0, v => v
  | fuel + 1, v => if v % 2 = 0 then dropTwos fuel (v / 2) else v

def parent (x : Nat) : Nat := dropTwos (3 * x + 1) (3 * x + 1)

theorem dropTwos_of_odd (fuel v : Nat) (h : v % 2 = 1) : dropTwos fuel v = v := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    simp [dropTwos, h]

theorem dropTwos_even_step (fuel v : Nat) (h : v % 2 = 0) :
    dropTwos (fuel + 1) v = dropTwos fuel (v / 2) := by
  simp [dropTwos, h]

theorem dropTwos_four (n : Nat) (hodd : n % 2 = 1) :
    dropTwos (4 * n) (4 * n) = n := by
  have heven : (4 * n) % 2 = 0 := by omega
  have hhalf : 4 * n / 2 = 2 * n := by omega
  have hpos : 2 ≤ 4 * n := by omega
  obtain ⟨m, hm⟩ : ∃ m, 4 * n = m + 1 + 1 := ⟨4 * n - 2, by omega⟩
  rw [hm, dropTwos_even_step]
  · have hh : (m + 1 + 1) / 2 = 2 * n := by omega
    rw [hh]
    have heven2 : (2 * n) % 2 = 0 := by omega
    obtain ⟨m2, hm2⟩ : ∃ m2, m + 1 = m2 + 1 := ⟨m, rfl⟩
    rw [hm2, dropTwos_even_step _ _ heven2]
    have hh2 : 2 * n / 2 = n := by omega
    rw [hh2, dropTwos_of_odd _ _ hodd]
  · rw [← hm]; exact heven

theorem dropTwos_two (n : Nat) (hodd : n % 2 = 1) :
    dropTwos (2 * n) (2 * n) = n := by
  have heven : (2 * n) % 2 = 0 := by omega
  obtain ⟨m, hm⟩ : ∃ m, 2 * n = m + 1 := ⟨2 * n - 1, by omega⟩
  rw [hm, dropTwos_even_step]
  · have hh : (m + 1) / 2 = n := by omega
    rw [hh, dropTwos_of_odd _ _ hodd]
  · rw [← hm]; exact heven

theorem green_slot_parent (x : Nat) (_hx : x % 2 = 1) :
    parent (4 * x + 5) = 3 * x + 4 := by
  have hodd : (3 * x + 4) % 2 = 1 := by omega
  have hval : 3 * (4 * x + 5) + 1 = 4 * (3 * x + 4) := by omega
  unfold parent
  rw [hval]
  exact dropTwos_four _ hodd

theorem first_row_parent (j : Nat) : parent (8 * j + 7) = 12 * j + 11 := by
  have hval : 3 * (8 * j + 7) + 1 = 2 * (12 * j + 11) := by omega
  have hodd : (12 * j + 11) % 2 = 1 := by omega
  unfold parent
  rw [hval]
  exact dropTwos_two _ hodd

theorem two_red_example :
    4 * 535 + 1 = 2141 ∧ (2 * 2141 - 1) / 3 = 1427 ∧ (2 * 1427 - 1) / 3 = 951 := by
  decide

theorem other_route :
    (4 * 535 - 1) / 3 = 713 ∧ 4 * 713 + 1 = 2853 ∧ 3 * 951 = 2853 := by
  decide

theorem triple_parent_example : parent 2853 = 535 := by
  decide

theorem vine_formula_example : (16 * 535 - 1) / 9 = 951 ∧ (16 * 535 - 1) / 3 = 2853 := by
  decide

theorem tripling_identity (b : Nat) (h : 9 ∣ 16 * b - 1) :
    (16 * b - 1) / 3 = 3 * ((16 * b - 1) / 9) := by
  rcases h with ⟨t, ht⟩
  have e9 : (16 * b - 1) / 9 = t := by
    rw [ht]
    exact Nat.mul_div_cancel_left t (by decide)
  have e3 : (16 * b - 1) / 3 = 3 * t := by
    rw [ht, show 9 * t = 3 * (3 * t) by omega]
    exact Nat.mul_div_cancel_left (3 * t) (by decide)
  omega

theorem scaled_planting (u : Nat) : 3 * (4 * u + 1) = 4 * (3 * u) + 3 := by
  omega

theorem scaled_chain : 4 * 3 + 3 = 15 ∧ 4 * 15 + 3 = 63 ∧ 4 * 63 + 3 = 255 := by
  decide

theorem green_tripling_form (j : Nat) : 3 * (8 * j + 1) = 4 * (6 * j + 1) - 1 := by
  omega

theorem green_child_form (j : Nat) : (4 * (6 * j + 1) - 1) / 3 = 8 * j + 1 := by
  omega

theorem neighbour_rows_are_earlier (j : Nat) :
    8 * j + 7 < 12 * j + 11 ∧ 6 * j + 1 < 24 * j + 3 ∧
    6 * j + 3 < 24 * j + 15 ∧ 6 * j + 3 < 12 * j + 7 := by
  omega

theorem last_row_identities (j : Nat) :
    72 * j + 45 = 4 * (18 * j + 11) + 1 ∧
    2 * (18 * j + 11) - 1 = 3 * (12 * j + 7) := by
  omega

theorem worked_row_end (j : Nat) :
    216 * j + 45 - 1 = 4 * (54 * j + 11) ∧
    2 * (54 * j + 11) - 1 = 3 * (36 * j + 7) := by
  omega

theorem right_neighbour_of_planted_vine (j : Nat) :
    4 * (6 * j + 3) + 3 = 24 * j + 15 := by
  omega

theorem left_neighbour_targets (j : Nat) :
    4 * (6 * j + 1) + 1 - 2 = 24 * j + 3 := by
  omega

theorem one_mod_four_parent_bound (n : Nat) (hn : 1 < n) (h4 : n % 4 = 1) :
    (3 * n + 1) / 4 < n := by
  omega

theorem residue_three_mod_four :
    (11 : Nat) % 4 = 3 ∧ 23 % 4 = 3 ∧ 35 % 4 = 3 ∧
    3 % 4 = 3 ∧ 7 % 4 = 3 ∧ 15 % 4 = 3 ∧
    19 % 4 = 3 ∧ 27 % 4 = 3 ∧ 31 % 4 = 3 := by
  decide

theorem green_vine_family (h : Nat) : (2 * 4 ^ h + 1) % 3 = 0 := by
  have := four_pow_mod_three h
  omega

theorem horizon_start_counts (h : Nat) :
    2 * h + 2 = 2 * (h + 1) := by
  omega

theorem seed_shares_parent_examples :
    parent 5 = parent 1 ∧ parent 13 = parent 3 ∧ parent 21 = parent 5 := by
  decide

theorem red_slot_examples :
    parent 7 = 11 ∧ parent 11 = 17 ∧ parent 15 = 23 ∧ parent 19 = 29 := by
  decide

theorem blind_bud_example : 2853 % 3 = 0 := by decide

theorem horizon_family_examples :
    (2 * 4 ^ 2 + 1) = 33 ∧ (2 * 4 ^ 3 + 1) = 129 ∧ (2 * 4 ^ 4 + 1) = 513 := by
  decide

theorem horizon_paths_h2 :
    parent 33 = 25 ∧ parent 99 = 149 ∧
    (33 : Nat) ≠ 99 ∧ 33 ≠ 149 ∧ 25 ≠ 99 ∧ 25 ≠ 149 := by
  decide

theorem horizon_paths_h3 :
    parent 129 = 97 ∧ parent 97 = 73 ∧
    parent 387 = 581 ∧ parent 581 = 109 ∧
    (129 : Nat) ≠ 387 ∧ 129 ≠ 581 ∧ 129 ≠ 109 ∧
    97 ≠ 387 ∧ 97 ≠ 581 ∧ 97 ≠ 109 ∧
    73 ≠ 387 ∧ 73 ≠ 581 ∧ 73 ≠ 109 := by
  decide

end LineageTransferCounts
