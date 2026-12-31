import SisterSeedDigits

/-!
# SisterSeedFamily

Pages 5 to 8 of Sister seeds and axils, in pure natural numbers.
Division by three is cleared: a green, a red and a planting are written
through 3 * next + 1 = 4 * x, 3 * next + 1 = 2 * x and 4 * x + 1.
-/

namespace LeanStructural

/-- Page 6. Two greens and one red, the block F, sends x to (32 x - 23) / 27. -/
theorem block_F {x a b c : Nat}
    (h1 : 3 * a + 1 = 4 * x) (h2 : 3 * b + 1 = 4 * a) (h3 : 3 * c + 1 = 2 * b) :
    27 * c + 23 = 32 * x := by
  omega

/-- Page 6. Two greens and a planting, the block H, sends x to (64 x - 19) / 9. -/
theorem block_H {x a b : Nat}
    (h1 : 3 * a + 1 = 4 * x) (h2 : 3 * b + 1 = 4 * a) :
    9 * (4 * b + 1) + 19 = 64 * x := by
  omega

/-- Page 7. Modulo 25 the block F acts as 16 x + 1. -/
theorem block_F_mod_twentyfive {x c : Nat} (h : 27 * c + 23 = 32 * x) :
    c % 25 = (16 * x + 1) % 25 := by
  omega

/-- Page 7. Modulo 25 the block H acts as 9 - 4 x, that is 21 x + 9. -/
theorem block_H_mod_twentyfive {x t : Nat} (h : 9 * t + 19 = 64 * x) :
    t % 25 = (21 * x + 9) % 25 := by
  omega

/-- Page 7. The smaller rule: if the return modulo 25 is x - 10 j, written x + (25 - 10 j mod 25),
a return forces j to be a multiple of 5. -/
theorem smaller_rule_position {x j : Nat}
    (h : (x + (25 - (10 * j) % 25)) % 25 = x % 25) : j % 5 = 0 := by
  omega

/-- Page 7. If a route x maps to A x + B modulo m returns at some residue,
then every common divisor of A - 1 and m divides B. -/
theorem route_return_divides {A B m x d : Nat} (hA : 1 ≤ A)
    (hdA : ∃ e, A - 1 = d * e) (hdm : ∃ f, m = d * f)
    (h : (A * x + B) % m = x % m) : ∃ g, B = d * g := by
  obtain ⟨e, he⟩ := hdA
  obtain ⟨f, hf⟩ := hdm
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · subst hd0
    have hm0 : m = 0 := by omega
    subst hm0
    simp only [Nat.mod_zero] at h
    have hA1 : A = 1 := by omega
    rw [hA1, Nat.one_mul] at h
    exact ⟨0, by omega⟩
  have hAx : A * x = x + (A - 1) * x := by
    have hA' : A = (A - 1) + 1 := by omega
    calc A * x = ((A - 1) + 1) * x := by rw [← hA']
      _ = (A - 1) * x + x := by rw [Nat.add_mul, Nat.one_mul]
      _ = x + (A - 1) * x := Nat.add_comm _ _
  have hdx : d ∣ (A - 1) * x := ⟨e * x, by rw [he, Nat.mul_assoc]⟩
  have hdm' : d ∣ m := ⟨f, hf⟩
  -- the two sides differ by a multiple of m
  have hsplit1 : A * x + B = m * ((A * x + B) / m) + (A * x + B) % m := (Nat.div_add_mod _ _).symm
  have hsplit2 : x = m * (x / m) + x % m := (Nat.div_add_mod _ _).symm
  rcases Nat.le_total (x / m) ((A * x + B) / m) with hle | hle
  · obtain ⟨t, ht⟩ := Nat.le.dest hle
    have hdiff : (A - 1) * x + B = m * t := by
      have : m * ((A * x + B) / m) = m * (x / m) + m * t := by rw [← ht, Nat.mul_add]
      omega
    have hdsum : d ∣ (A - 1) * x + B := by rw [hdiff]; exact Nat.dvd_trans hdm' (Nat.dvd_mul_right m t)
    obtain ⟨g1, hg1⟩ := hdsum
    obtain ⟨g2, hg2⟩ := hdx
    have hle2 : g2 ≤ g1 := by
      rcases Nat.lt_or_ge g1 g2 with hlt | hge
      · have : d * g1 < d * g2 := Nat.mul_lt_mul_of_pos_left hlt (by
          rcases Nat.eq_zero_or_pos d with hd0 | hdpos
          · subst hd0; omega
          · exact hdpos)
        omega
      · exact hge
    refine ⟨g1 - g2, ?_⟩
    have : d * (g1 - g2) = d * g1 - d * g2 := Nat.mul_sub d g1 g2
    omega
  · obtain ⟨t, ht⟩ := Nat.le.dest hle
    have hdiff : (A - 1) * x + B + m * t = 0 := by
      have : m * (x / m) = m * ((A * x + B) / m) + m * t := by rw [← ht, Nat.mul_add]
      omega
    have ht0 : t = 0 := by
      rcases Nat.eq_zero_or_pos t with h0 | hpos
      · exact h0
      · have hmpos : 0 < m := by
          rcases Nat.eq_zero_or_pos m with hm0 | hmpos
          · subst hm0
            simp only [Nat.mod_zero] at h
            omega
          · exact hmpos
        have hpos2 : 0 < m * t := Nat.mul_pos hmpos hpos
        omega
    subst ht0
    have hB0 : B = 0 := by omega
    exact ⟨0, by omega⟩

/-- Page 4, final PDF, first row. The shift 6 n + 4 vanishes modulo five exactly when n ≡ 1 modulo five. -/
theorem first_row_return_condition (n : Nat) : (6 * n + 4) % 5 = 0 ↔ n % 5 = 1 := by
  omega

/-- Page 4, final PDF, second row. The shift x - 6 n - 2 is zero modulo five exactly when n ≡ 3 modulo five,
written with the shift 6 n + 2. -/
theorem second_row_return_condition (n : Nat) : (6 * n + 2) % 5 = 0 ↔ n % 5 = 3 := by
  omega

/-- Page 6. 12,500 = 4 * 5^5 and 31,250 = 2 * 5^6. -/
theorem length_steps : 4 * 5 ^ 5 = 12500 ∧ 2 * 5 ^ 6 = 31250 := by
  decide

/-- Page 8. The bound used to choose the precision: the construction asks 5^k > 40 M * 9 * 32^(2 n). -/
theorem construction_bound_example : 40 * 10 * 9 * 32 ^ (2 * 6) < 5 ^ 31 := by
  decide

/-- Page 6. Four greens fix 1 and multiply the difference from 1 by 256/81:
if 3 y + 1 = 4 x four times over, then 81 (y - 1) = 256 (x - 1), cleared. -/
theorem four_greens_fix_one {x a b c y : Nat}
    (h1 : 3 * a + 1 = 4 * x) (h2 : 3 * b + 1 = 4 * a)
    (h3 : 3 * c + 1 = 4 * b) (h4 : 3 * y + 1 = 4 * c) :
    81 * y + 175 = 256 * x := by
  omega

/-- Page 6. Two reds fix -1 and multiply the difference from -1 by 4/9:
if 3 a + 1 = 2 x and 3 y + 1 = 2 a, then 9 (y + 1) = 4 (x + 1). -/
theorem two_reds_fix_minus_one {x a y : Nat}
    (h1 : 3 * a + 1 = 2 * x) (h2 : 3 * y + 1 = 2 * a) :
    9 * (y + 1) = 4 * (x + 1) := by
  omega

end LeanStructural
