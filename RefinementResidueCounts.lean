set_option maxHeartbeats 400000

/-!
  The two displayed nested residue sequences, and the displayed step count.
-/

namespace RefinementResidueCounts

theorem five_survives (n : Nat) (hn : 3 ≤ n) :
    5 % (2 ^ n) = 5 := by
  have h : 8 ≤ 2 ^ n := by
    have : 2 ^ 3 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    simpa using this
  exact Nat.mod_eq_of_lt (by omega)

theorem zero_residue (n : Nat) :
    0 % (2 ^ n) = 0 := by
  exact Nat.zero_mod _

theorem positive_not_divisible_by_all_powers (x : Nat) (hx : 1 ≤ x) :
    ¬ (2 ^ (x + 1) ∣ x) := by
  intro h
  have hle : 2 ^ (x + 1) ≤ x := Nat.le_of_dvd (by omega) h
  have hpow : x + 1 < 2 ^ (x + 1) := Nat.lt_pow_self (by decide)
  omega

theorem twelve_plus_one :
    12 + 1 = 13 := by
  decide

theorem displayed_moduli :
    2 ^ 1 = 2 ∧ 2 ^ 2 = 4 ∧ 2 ^ 3 = 8 ∧ 2 ^ 4 = 16 := by
  decide

theorem five_small_residues :
    5 % 2 = 1 ∧ 5 % 4 = 1 ∧ 5 % 8 = 5 ∧ 5 % 16 = 5 := by
  decide

end RefinementResidueCounts
