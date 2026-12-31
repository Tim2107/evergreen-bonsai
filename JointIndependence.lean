import JointPrimeDimensions

/-!
# JointIndependence

Pages 11–13 of Three dimensions at a joint: the seed table of G2 R2 P,
the type-five separation from twos and threes, and the sinus formula.
-/

namespace LeanStructural

/-- The route G2 R2 P sends s to (256s − 211)/81, written as 81·T + 211 = 256·s. -/
theorem g2r2_planting_map {s a b c t : Nat}
    (h1 : 3 * a + 1 = 4 * s) (h2 : 3 * b + 1 = 4 * a)
    (h3 : 3 * c + 1 = 2 * b) (h4 : 3 * t + 1 = 2 * c) :
    81 * (4 * t + 1) + 211 = 256 * s := by
  omega

/-- The seeds of this shape are 901 + 1944j, and the planted seeds are 2845 + 6144j. -/
theorem seed_table_g2r2 (j : Nat) :
    81 * (2845 + 6144 * j) + 211 = 256 * (901 + 1944 * j) := by
  omega

/-- The planted seed differs from the seed by 1944·(1 + 216j/81) in the cleared form:
T(s) − s = 1944 + 4200j for s = 901 + 1944j. -/
theorem seed_table_gap (j : Nat) :
    (2845 + 6144 * j) - (901 + 1944 * j) = 1944 + 4200 * j := by
  omega

/-- Every planted seed of this table differs from its seed by a multiple of 1944 = 2^3·3^5
only at the first row; in all rows the difference is 4 modulo five, that is −1 modulo five. -/
theorem planted_minus_seed_mod_five (j : Nat) :
    ((2845 + 6144 * j) - (901 + 1944 * j)) % 5 = 4 := by
  omega

/-- If the planted seed lands on the same table, 81k = 81 + 256j. -/
theorem landing_relation {j k : Nat}
    (h : 2845 + 6144 * j = 901 + 1944 * k) : 81 * k = 81 + 256 * j := by
  omega

/-- Row 81m plants row 1 + 256m. -/
theorem row_lands_on_row (m : Nat) :
    2845 + 6144 * (81 * m) = 901 + 1944 * (1 + 256 * m) := by
  omega

/-- For every seed of the table, the difference of the planted seed and the seed is nonzero modulo five,
even though the first gap is divisible by 2^3 and 3^5. -/
theorem type_five_separates (j : Nat) :
    ((2845 + 6144 * j) - (901 + 1944 * j)) % 5 ≠ 0 := by
  omega

/-- The sinus formula satisfies the recurrence x_{i+1} = (32 x_i − 23)/27,
written as 27·(numerator at i+1) = 32·(numerator at i) − 23·5, cleared. -/
theorem sinus_formula_step (n i : Nat) (hi : i < n) :
    27 * (23 + 456 * 32 ^ (i + 1) * 27 ^ (n - (i + 1))) +
      23 * 5 = 32 * (23 + 456 * 32 ^ i * 27 ^ (n - i)) := by
  have hpow : 27 ^ (n - i) = 27 ^ (n - (i + 1)) * 27 := by
    rw [← Nat.pow_succ]
    congr 1
    omega
  rw [hpow, Nat.pow_succ]
  -- 27*(23 + 456*32^(i+1)*27^(n-i-1)) + 115 = 32*(23 + 456*32^i*(27^(n-i-1)*27))
  generalize 32 ^ i = A at *
  generalize 27 ^ (n - (i + 1)) = B at *
  have e1 : 456 * (32 * A) * B = 14592 * (A * B) := by
    calc 456 * (32 * A) * B = (456 * 32) * (A * B) := by ac_rfl
      _ = 14592 * (A * B) := rfl
  have e2 : 456 * A * (B * 27) = 12312 * (A * B) := by
    calc 456 * A * (B * 27) = (456 * 27) * (A * B) := by ac_rfl
      _ = 12312 * (A * B) := rfl
  simp only [Nat.mul_add]
  rw [Nat.mul_comm A 32, e1, e2]
  omega

end LeanStructural
