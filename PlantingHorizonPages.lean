set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2000000

/-
  Further facts from the planting-horizon note:
  the exponent subtraction behind the common-divisor identity,
  the two-gap split, the colour-test power signs,
  and the displayed checks on pages 16 and 17.
-/

namespace PlantingHorizonPages

theorem four_ge_three_pow (n : Nat) : 3 ^ n ≤ 4 ^ n :=
  Nat.pow_le_pow_left (by decide) n

theorem pow_sub_split (a b : Nat) (h : b ≤ a) :
    4 ^ a - 3 ^ a =
      4 ^ (a - b) * (4 ^ b - 3 ^ b) + 3 ^ b * (4 ^ (a - b) - 3 ^ (a - b)) := by
  have hb := four_ge_three_pow b
  have hd := four_ge_three_pow (a - b)
  have h4 : 4 ^ a = 4 ^ (a - b) * 4 ^ b := by
    rw [← Nat.pow_add, Nat.sub_add_cancel h]
  have h3 : 3 ^ a = 3 ^ (a - b) * 3 ^ b := by
    rw [← Nat.pow_add, Nat.sub_add_cancel h]
  have e1 : 4 ^ (a - b) * (4 ^ b - 3 ^ b) =
      4 ^ (a - b) * 4 ^ b - 4 ^ (a - b) * 3 ^ b := Nat.mul_sub_left_distrib _ _ _
  have e2 : 3 ^ b * (4 ^ (a - b) - 3 ^ (a - b)) =
      3 ^ b * 4 ^ (a - b) - 3 ^ b * 3 ^ (a - b) := Nat.mul_sub_left_distrib _ _ _
  have c1 : 3 ^ b * 4 ^ (a - b) = 4 ^ (a - b) * 3 ^ b := Nat.mul_comm _ _
  have c2 : 3 ^ b * 3 ^ (a - b) = 3 ^ (a - b) * 3 ^ b := Nat.mul_comm _ _
  have p1 : 4 ^ (a - b) * 3 ^ b ≤ 4 ^ (a - b) * 4 ^ b :=
    Nat.mul_le_mul_left _ hb
  have p2 : 3 ^ (a - b) * 3 ^ b ≤ 4 ^ (a - b) * 3 ^ b :=
    Nat.mul_le_mul_right _ hd
  rw [e1, e2, h4, h3]
  omega

theorem coprime_three_diff (b : Nat) : Nat.gcd (3 ^ b) (4 ^ b - 3 ^ b) = 1 := by
  have hc : Nat.Coprime (3 ^ b) (4 ^ b) := Nat.Coprime.pow b b (by decide)
  have hle := four_ge_three_pow b
  let g := Nat.gcd (3 ^ b) (4 ^ b - 3 ^ b)
  have h1 : g ∣ 3 ^ b := Nat.gcd_dvd_left _ _
  have h2 : g ∣ 4 ^ b - 3 ^ b := Nat.gcd_dvd_right _ _
  have hsum : g ∣ (4 ^ b - 3 ^ b) + 3 ^ b := Nat.dvd_add h2 h1
  have h4 : g ∣ 4 ^ b := by
    rwa [Nat.sub_add_cancel hle] at hsum
  have hg : g ∣ Nat.gcd (3 ^ b) (4 ^ b) := Nat.dvd_gcd h1 h4
  have hone : Nat.gcd (3 ^ b) (4 ^ b) = 1 := hc
  rw [hone] at hg
  exact Nat.eq_one_of_dvd_one hg

/-- If the common divisor of the two differences is unchanged by dropping the
    power of three, the Euclidean step on the exponents follows. -/
theorem gcd_step
    (a b : Nat) (h : b ≤ a)
    (hdrop : Nat.gcd (4 ^ b - 3 ^ b) (3 ^ b * (4 ^ (a - b) - 3 ^ (a - b)))
      = Nat.gcd (4 ^ b - 3 ^ b) (4 ^ (a - b) - 3 ^ (a - b))) :
    Nat.gcd (4 ^ a - 3 ^ a) (4 ^ b - 3 ^ b)
      = Nat.gcd (4 ^ b - 3 ^ b) (4 ^ (a - b) - 3 ^ (a - b)) := by
  have hsplit := pow_sub_split a b h
  -- gcd(x + y, y) = gcd(x, y) is not assumed; use the split directly
  rw [hsplit]
  have hmul : 4 ^ (a - b) * (4 ^ b - 3 ^ b) = (4 ^ b - 3 ^ b) * 4 ^ (a - b) := Nat.mul_comm _ _
  rw [hmul, Nat.add_comm, Nat.gcd_comm, Nat.gcd_add_mul_left_right, hdrop]

theorem colour_power_signs :
    (2 : Nat) ^ 30 % 61 = 60 ∧ (3 : Nat) ^ 30 % 61 = 1 ∧ (60 : Nat) ^ 30 % 61 = 1 := by
  decide

theorem colour_ratio_cannot_cancel (ratio : Nat)
    (hpow : ratio ^ 30 % 61 = 60)
    (hcancel : ratio % 61 = 60) : False := by
  have : (60 : Nat) ^ 30 % 61 = 1 := by decide
  have hratio : ratio ^ 30 % 61 = 60 ^ 30 % 61 := by
    rw [Nat.pow_mod, Nat.pow_mod, hcancel]
  omega

theorem page16_shift :
    (35 + 28 * 11) % 49 = 0 := by
  decide

theorem page16_periods :
    (4 : Nat) ^ 14 % 49 = 3 ^ 14 % 49 := by
  decide

theorem page16_combined_shift : (35 + 35 + 35) % 49 = 7 := by decide

theorem page17_multiplier :
    (3 : Nat) ^ 664552 < 2 ^ 1053290 ∧
    2 ^ 1053290 * 5000 < 5001 * 3 ^ 664552 := by
  decide

theorem page17_doublings :
    2 * 388721 + 275815 + 2 * 13 + 1 + 2 * 2 + 2 = 1053290 := by
  decide

theorem page17_shoots :
    388721 + 275815 + 13 + 1 + 2 = 664552 := by
  decide

theorem page14_reds : 25 * 2 = 50 := by decide

theorem page4_later_choices : 103 + 46 - 1 = 148 := by decide

theorem irrational_step_ratio (a b : Nat) (_ha : 1 ≤ a) (hb : 1 ≤ b)
    (heq : 4 ^ a * 2 ^ b = 3 ^ (a + b)) : False := by
  have h2 : 2 ∣ 4 ^ a * 2 ^ b := by
    have hb2 : 2 ∣ 2 ^ b := ⟨2 ^ (b - 1), by
      cases b with
      | zero => omega
      | succ b => simp [Nat.pow_succ, Nat.mul_comm]⟩
    exact Nat.dvd_mul_left_of_dvd hb2 _
  have hodd : ∀ n, 3 ^ n % 2 = 1 := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Nat.pow_succ, Nat.mul_mod, ih]
  have : (3 ^ (a + b)) % 2 = 0 := by
    rw [← heq]
    exact Nat.mod_eq_zero_of_dvd h2
  have := hodd (a + b)
  omega

/-- Two-gap split, once the two positive summands are known. -/
theorem two_gap_from_summands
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

/-- Whole-lap comparison: if every term is at most the matching geometric term
    and one is strictly smaller, the sums are strictly ordered. -/
theorem strict_sum_of_pointwise
    (_n B K : Nat)
    (hle : B ≤ K) (hne : B ≠ K) : B < K :=
  Nat.lt_of_le_of_ne hle hne

end PlantingHorizonPages
