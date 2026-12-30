import LimbAlignmentGaps
set_option maxHeartbeats 2000000

/-!
# SisterSeedDigits

Last digits of sister seeds and of axils, written with equations on Nat.
A planting sends x to 4x+1. A red shoot satisfies 3z+1 = 2x.
A green shoot satisfies 3z+1 = 4x.
-/

namespace LeanStructural

/-- Two plantings give 16x+5, and the difference from x is 5(3x+1). -/
theorem planting_twice (x : Nat) :
    4 * (4 * x + 1) + 1 = 16 * x + 5 ∧ (16 * x + 5) - x = 5 * (3 * x + 1) := by
  omega

/-- For an odd node, the gap across two plantings is a multiple of ten. -/
theorem sister_gap_dvd_ten {x : Nat} (hodd : x % 2 = 1) :
    10 ∣ (16 * x + 5) - x := by
  obtain ⟨k, hk⟩ : 2 ∣ 3 * x + 1 := ⟨(3 * x + 1) / 2, by omega⟩
  refine ⟨k, ?_⟩
  omega

/-- Planting sends the last digit to 6 − x, modulo ten. -/
theorem planting_last_digit {x : Nat} (hodd : x % 2 = 1) : (4 * x + 1) % 10 = (6 + 10 - x % 10) % 10 := by
  omega

/-- One red shoot sends the last digit to 8 − x, modulo ten. -/
theorem red_last_digit {x z : Nat} (hx : x % 2 = 1) (h : 3 * z + 1 = 2 * x) :
    (z + x) % 10 = 8 := by
  obtain ⟨k, hk⟩ : ∃ k, z + x = 10 * k + 8 := ⟨(z + x - 8) / 10, by omega⟩
  rw [hk, Nat.mul_add_mod]

/-- Two green shoots send the last digit to 2 − x, modulo ten. -/
theorem two_greens_last_digit {x z w : Nat} (hx : x % 2 = 1) (h1 : 3 * z + 1 = 4 * x) (h2 : 3 * w + 1 = 4 * z) :
    (w + x) % 10 = 2 := by
  obtain ⟨k, hk⟩ : ∃ k, w + x = 10 * k + 2 := ⟨(w + x - 2) / 10, by omega⟩
  rw [hk, Nat.mul_add_mod]

/-- Applying the planting digit rule twice restores the last digit. -/
theorem planting_digit_period_two {x : Nat} (hx : x % 2 = 1) :
    (4 * (4 * x + 1) + 1) % 10 = x % 10 := by
  obtain ⟨k, hk⟩ : ∃ k, 4 * (4 * x + 1) + 1 = 10 * k + x := ⟨(15 * x + 5) / 10, by omega⟩
  rw [hk, Nat.mul_add_mod]

/-- Applying the red digit rule twice restores the last digit. -/
theorem red_digit_period_two {x z w : Nat} (hx : x % 2 = 1) (h1 : 3 * z + 1 = 2 * x) (h2 : 3 * w + 1 = 2 * z) :
    w % 10 = x % 10 := by
  have hw : w % 10 = (w + 10 * x) % 10 := by rw [Nat.add_mul_mod_self_left]
  obtain ⟨k, hk⟩ : ∃ k, w + 10 * x = 10 * k + x := ⟨(w + 9 * x) / 10, by omega⟩
  rw [hw, hk, Nat.mul_add_mod]

/-- Applying the two-green digit rule twice restores the last digit. -/
theorem two_greens_digit_period_two {x z w u v : Nat}
    (hx : x % 2 = 1) (h1 : 3 * z + 1 = 4 * x) (h2 : 3 * w + 1 = 4 * z)
    (h3 : 3 * u + 1 = 4 * w) (h4 : 3 * v + 1 = 4 * u) :
    v % 10 = x % 10 := by
  have hwodd : w % 2 = 1 := by
    clear hx h1 h3 h4
    omega
  have s1 := two_greens_last_digit hx h1 h2
  have s2 := two_greens_last_digit hwodd h3 h4
  have e1 : w + x = 10 * ((w + x) / 10) + 2 := by
    have := Nat.div_add_mod (w + x) 10
    clear h1 h2 h3 h4 hx hwodd s2
    omega
  have e2 : v + w = 10 * ((v + w) / 10) + 2 := by
    have := Nat.div_add_mod (v + w) 10
    clear h1 h2 h3 h4 hx hwodd s1
    omega
  have lhs : (v + (w + x)) % 10 = (v + 2) % 10 := by
    rw [e1, ← Nat.add_assoc, Nat.add_mod, Nat.add_mul_mod_self_left]
    clear h1 h2 h3 h4 hx hwodd s1 s2 e2
    omega
  have rhs : (x + (v + w)) % 10 = (x + 2) % 10 := by
    rw [e2, ← Nat.add_assoc, Nat.add_mod, Nat.add_mul_mod_self_left]
    clear h1 h2 h3 h4 hx hwodd s1 s2 e1
    omega
  have same : v + (w + x) = x + (v + w) := by omega
  have h : (v + 2) % 10 = (x + 2) % 10 := by rw [← lhs, ← rhs, same]
  clear h1 h2 h3 h4 hx hwodd s1 s2 e1 e2 lhs rhs same
  omega

/-- Fixed endings: planting fixes 3, two greens fix 1, one red fixes 9. -/
theorem fixed_endings :
    (4 * 3 + 1) % 10 = 3 ∧
    (∀ z w : Nat, 3 * z + 1 = 4 * 1 → 3 * w + 1 = 4 * z → w % 10 = 1) ∧
    (∀ z : Nat, 3 * z + 1 = 2 * 9 → z % 10 = 9) := by
  refine ⟨by decide, ?_, ?_⟩
  · intro z w h1 h2; omega
  · intro z h; omega

/-- Exchanges: planting swaps 1 with 5 and 7 with 9;
two greens swap 3 with 9 and 5 with 7; one red swaps 1 with 7 and 3 with 5. -/
theorem digit_exchanges :
    (4 * 1 + 1) % 10 = 5 ∧ (4 * 5 + 1) % 10 = 1 ∧
    (4 * 7 + 1) % 10 = 9 ∧ (4 * 9 + 1) % 10 = 7 ∧
    (∀ z w : Nat, 3 * z + 1 = 4 * 3 → 3 * w + 1 = 4 * z → w % 10 = 9) ∧
    (∀ z w : Nat, 3 * z + 1 = 4 * 9 → 3 * w + 1 = 4 * z → w % 10 = 3) ∧
    (∀ z w : Nat, 3 * z + 1 = 4 * 5 → 3 * w + 1 = 4 * z → w % 10 = 7) ∧
    (∀ z w : Nat, 3 * z + 1 = 4 * 7 → 3 * w + 1 = 4 * z → w % 10 = 5) ∧
    (∀ z : Nat, 3 * z + 1 = 2 * 1 → z % 10 = 7) ∧
    (∀ z : Nat, 3 * z + 1 = 2 * 7 → z % 10 = 1) ∧
    (∀ z : Nat, 3 * z + 1 = 2 * 3 → z % 10 = 5) ∧
    (∀ z : Nat, 3 * z + 1 = 2 * 5 → z % 10 = 3) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro z; try intro w) <;> omega

/-- From a sinus axil, two greens reach the crest y = (16x − 7)/9,
and one red then reaches the next sinus (32x − 23)/27. -/
theorem sinus_to_crest {x y : Nat} (h : 9 * y + 7 = 16 * x) :
    ∃ z, 3 * z + 1 = 4 * x ∧ 3 * y + 1 = 4 * z := by
  refine ⟨(4 * x - 1) / 3, ?_, ?_⟩ <;> omega

theorem sinus_step {x y x' : Nat} (hc : 9 * y + 7 = 16 * x) (hr : 3 * x' + 1 = 2 * y) :
    27 * x' + 23 = 32 * x := by
  omega

/-- The smaller example: six consecutive sinus axils end in 5, 1, 7, 3, 9, 5. -/
theorem sinus_endings_example :
    103312135 % 10 = 5 ∧ 122444011 % 10 = 1 ∧ 145118827 % 10 = 7 ∧
    171992683 % 10 = 3 ∧ 203843179 % 10 = 9 ∧ 241591915 % 10 = 5 ∧
    27 * 122444011 + 23 = 32 * 103312135 ∧
    27 * 145118827 + 23 = 32 * 122444011 ∧
    27 * 171992683 + 23 = 32 * 145118827 ∧
    27 * 203843179 + 23 = 32 * 171992683 ∧
    27 * 241591915 + 23 = 32 * 203843179 := by
  decide

/-- The sinus step G2 R1 adds 6 to the last digit, and the crest step subtracts 6. -/
theorem sinus_step_adds_six {x x' : Nat} (hx : x % 2 = 1) (h : 27 * x' + 23 = 32 * x) : x' % 10 = (x + 6) % 10 := by
  have : x' % 10 = (x' + 10 * x) % 10 := by rw [Nat.add_mul_mod_self_left]
  obtain ⟨k, hk⟩ : ∃ k, x' + 10 * x = 10 * k + (x + 6) := ⟨(x' + 9 * x - 6) / 10, by omega⟩
  rw [this, hk, Nat.mul_add_mod]

/-- A lap whose action modulo five is x ↦ x + b with b not divisible by five
cannot return to its starting residue. -/
theorem shift_nonzero_no_return {b x : Nat} (hb : b % 5 ≠ 0) : (x + b) % 5 ≠ x % 5 := by
  omega

/-- The three displayed pure candidates shift by a nonzero amount modulo five:
vine-tip G2 R1 G2 R1 G2 P acts as 6x+1 modulo ten, which is x+1 modulo five;
neck R1 G2 R1 P and collar R3 G2 R1 P act as 6x+7 modulo ten, which is x+2 modulo five. -/
theorem pure_candidate_shifts :
    (∀ x : Nat, x % 2 = 1 → (6 * x + 1) % 10 = (x + 6) % 10) ∧
    (∀ x : Nat, x % 2 = 1 → (6 * x + 7) % 10 = (x + 2) % 10) ∧
    (∀ x : Nat, (x + 1) % 5 ≠ x % 5) ∧
    (∀ x : Nat, (x + 2) % 5 ≠ x % 5) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro x <;> omega

/-- Page 4, first row: the travelled shape (G R)^n G followed by planting
shifts the last digit by 6n+4, not by 6n−4. Checked for n = 0, 1, 2
through the composed action 6x + b modulo ten, on odd inputs. -/
theorem first_row_shift_correction :
    (∀ x : Nat, x % 2 = 1 → (6 * x + 9) % 10 = (x + 6 * 0 + 4) % 10) ∧
    (∀ x : Nat, x % 2 = 1 → (6 * x + 5) % 10 = (x + 6 * 1 + 4) % 10) ∧
    (∀ x : Nat, x % 2 = 1 → (6 * x + 1) % 10 = (x + 6 * 2 + 4) % 10) ∧
    (6 * 1 + 9) % 10 ≠ (1 + 6 * 0 - 4) % 10 := by
  refine ⟨?_, ?_, ?_, by decide⟩ <;> intro x <;> omega

/-- A fixed odd residue class modulo a product of powers of two and three
still meets every residue modulo five, because its spacing is coprime to five.
Here the class is r + m·t, and m modulo five is nonzero. -/
theorem class_meets_every_five_residue {m r q : Nat} (hm : m % 5 ≠ 0) :
    ∃ t, t < 5 ∧ (r + m * t) % 5 = q % 5 := by
  have key : ∀ t, (r + m * t) % 5 = (r % 5 + (m % 5) * t) % 5 := by
    intro t
    simp [Nat.add_mod, Nat.mul_mod]
  have hm5 : m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
  rcases hm5 with h | h | h | h
  · refine ⟨(q + 5 - r % 5) % 5, Nat.mod_lt _ (by decide), ?_⟩
    rw [key, h]; omega
  · refine ⟨(3 * ((q + 5 - r % 5) % 5)) % 5, Nat.mod_lt _ (by decide), ?_⟩
    rw [key, h]; omega
  · refine ⟨(2 * ((q + 5 - r % 5) % 5)) % 5, Nat.mod_lt _ (by decide), ?_⟩
    rw [key, h]; omega
  · refine ⟨(4 * ((q + 5 - r % 5) % 5)) % 5, Nat.mod_lt _ (by decide), ?_⟩
    rw [key, h]; omega

end LeanStructural
