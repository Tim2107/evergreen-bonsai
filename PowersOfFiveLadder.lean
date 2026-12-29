import SeedDistanceSealing

/-!
# PowersOfFiveLadder: the powers-of-five ladder of red lengths

Pure Nat. No outside hypotheses.

For the three-segment green-start shape with total green count `greenCount` and red
length `redLength`, the two sides of the slope are
`2 ^ (2 * greenCount + redLength + 2)` and `3 ^ (greenCount + redLength)`.
The slope is divisible by a power of five exactly when the two sides leave the same
remainder after division by that power of five.

The main fact: when the green count is even, for every five-depth `k ≥ 1` the red
lengths whose two sides agree modulo `5 ^ k` form exactly one residue family modulo
`2 * 5 ^ (k - 1)`. Each extra factor of five keeps one fifth of the surviving red
lengths. When the green count is odd, no red length ever makes the two sides agree
modulo five.
-/

namespace LeanStructural

/-! ## The two sides of the slope -/

/-- Left side of the slope: planted growth `4 * 2 ^ (2 * greenCount + redLength)`. -/
def slopeLeftSide (greenCount redLength : Nat) : Nat :=
  2 ^ (2 * greenCount + redLength + 2)

/-- Right side of the slope: path division `3 ^ (greenCount + redLength)`. -/
def slopeRightSide (greenCount redLength : Nat) : Nat :=
  3 ^ (greenCount + redLength)

/-- The two sides of the slope leave the same remainder after division by `5 ^ fiveDepth`. -/
def SlopeSidesAgree (fiveDepth greenCount redLength : Nat) : Prop :=
  SameRemainder (5 ^ fiveDepth) (slopeLeftSide greenCount redLength) (slopeRightSide greenCount redLength)

/-- Spacing of the ladder at a five-depth: `2 * 5 ^ (fiveDepth - 1)`. -/
def ladderSpacing (fiveDepth : Nat) : Nat := 2 * 5 ^ (fiveDepth - 1)

theorem slopeLeftSide_add (greenCount redLength extra : Nat) :
    slopeLeftSide greenCount (redLength + extra) = slopeLeftSide greenCount redLength * 2 ^ extra := by
  unfold slopeLeftSide
  rw [← Nat.pow_add]
  congr 1
  omega

theorem slopeRightSide_add (greenCount redLength extra : Nat) :
    slopeRightSide greenCount (redLength + extra) = slopeRightSide greenCount redLength * 3 ^ extra := by
  unfold slopeRightSide
  rw [← Nat.pow_add]
  congr 1
  omega

/-! ## Coprimality with five -/

theorem five_pow_coprime_two (fiveDepth : Nat) : Nat.Coprime (5 ^ fiveDepth) 2 := by
  have h5 : Nat.Coprime 5 2 := by decide
  exact h5.pow_left fiveDepth

theorem five_pow_coprime_three (fiveDepth : Nat) : Nat.Coprime (5 ^ fiveDepth) 3 := by
  have h5 : Nat.Coprime 5 3 := by decide
  exact h5.pow_left fiveDepth

theorem five_pow_coprime_four (fiveDepth : Nat) : Nat.Coprime (5 ^ fiveDepth) 4 := by
  have h5 : Nat.Coprime 5 4 := by decide
  exact h5.pow_left fiveDepth

theorem five_not_dvd_of_coprime_pow {fiveDepth value : Nat}
    (hCop : Nat.Coprime (5 ^ fiveDepth) value) (hDepth : fiveDepth ≥ 1) : ¬ 5 ∣ value := by
  intro hDvd
  have hFive : 5 ∣ 5 ^ fiveDepth := ⟨5 ^ (fiveDepth - 1), by rw [← Nat.pow_succ']; congr 1; omega⟩
  have hOne : 5 ∣ 1 := by
    have := Nat.dvd_gcd hFive hDvd
    rw [Nat.coprime_iff_gcd_eq_one.mp hCop] at this
    exact this
  omega

/-! ## Same remainder: balance, cancellation, powers -/

/-- If two numbers leave the same remainder, adding the complementary quotients balances them. -/
theorem sameRemainder_balance {modulus left right : Nat}
    (h : SameRemainder modulus left right) :
    left + modulus * (right / modulus) = right + modulus * (left / modulus) := by
  unfold SameRemainder at h
  have hLeft := Nat.mod_add_div left modulus
  have hRight := Nat.mod_add_div right modulus
  omega

/-- Adding a multiple of the modulus does not change the remainder. -/
theorem sameRemainder_add_mul (modulus value factor : Nat) :
    SameRemainder modulus (value + modulus * factor) value := by
  unfold SameRemainder
  exact Nat.add_mul_mod_self_left value modulus factor

/-- A larger modulus passes its agreement down to a divisor. -/
theorem sameRemainder_of_dvd {small big left right : Nat} (hDvd : small ∣ big)
    (h : SameRemainder big left right) : SameRemainder small left right := by
  unfold SameRemainder at *
  rw [← Nat.mod_mod_of_dvd left hDvd, ← Nat.mod_mod_of_dvd right hDvd, h]

/-- Cancelling a factor coprime to the modulus. -/
theorem sameRemainder_cancel {modulus factor left right : Nat}
    (hCop : Nat.Coprime modulus factor)
    (h : SameRemainder modulus (factor * left) (factor * right)) :
    SameRemainder modulus left right := by
  unfold SameRemainder at *
  rcases Nat.le_total right left with hLe | hLe
  · have hLe' : factor * right ≤ factor * left := Nat.mul_le_mul_left factor hLe
    have hDvd : modulus ∣ factor * left - factor * right := dvd_sub_of_mod_eq h hLe'
    rw [← Nat.mul_sub_left_distrib] at hDvd
    have hDvd' : modulus ∣ left - right := Nat.Coprime.dvd_of_dvd_mul_left hCop hDvd
    exact mod_eq_of_dvd_sub hDvd' hLe
  · have hLe' : factor * left ≤ factor * right := Nat.mul_le_mul_left factor hLe
    have hDvd : modulus ∣ factor * right - factor * left := dvd_sub_of_mod_eq (Eq.symm h) hLe'
    rw [← Nat.mul_sub_left_distrib] at hDvd
    have hDvd' : modulus ∣ right - left := Nat.Coprime.dvd_of_dvd_mul_left hCop hDvd
    exact Eq.symm (mod_eq_of_dvd_sub hDvd' hLe)

theorem sameRemainder_pow {modulus left right : Nat} (h : SameRemainder modulus left right) :
    ∀ exponent, SameRemainder modulus (left ^ exponent) (right ^ exponent) := by
  intro exponent
  induction exponent with
  | zero => rfl
  | succ exponent ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact SameRemainder.mul ih h

/-! ## First-order expansion of a power -/

/-- `(base + step) ^ exponent = base ^ exponent + exponent * base ^ (exponent - 1) * step
+ step * step * rest` for some `rest`. -/
theorem pow_add_firstOrder (base step : Nat) :
    ∀ exponent, ∃ rest,
      (base + step) ^ exponent =
        base ^ exponent + exponent * base ^ (exponent - 1) * step + step * step * rest := by
  intro exponent
  induction exponent with
  | zero => exact ⟨0, by simp⟩
  | succ exponent ih =>
    obtain ⟨rest, hRest⟩ := ih
    by_cases hZero : exponent = 0
    · subst hZero
      refine ⟨0, ?_⟩
      simp [Nat.pow_succ]
    · have hPow : base ^ (exponent - 1) * base = base ^ exponent := by
        rw [← Nat.pow_succ]
        congr 1
        omega
      refine ⟨base * rest + exponent * base ^ (exponent - 1) + step * rest, ?_⟩
      have e1 : base ^ exponent * base = base ^ (exponent + 1) := (Nat.pow_succ _ _).symm
      have e2 : exponent * base ^ (exponent - 1) * step * base = exponent * base ^ exponent * step := by
        rw [← hPow]; ac_rfl
      have e3 : step * step * rest * base = step * step * (base * rest) := by ac_rfl
      have e5 : exponent * base ^ (exponent - 1) * step * step =
          step * step * (exponent * base ^ (exponent - 1)) := by ac_rfl
      have e6 : step * step * rest * step = step * step * (step * rest) := by ac_rfl
      have hSimp : exponent + 1 - 1 = exponent := by omega
      have hCount : exponent * base ^ exponent * step + base ^ exponent * step =
          (exponent + 1) * base ^ exponent * step := by
        rw [Nat.add_mul, Nat.add_mul]
        ac_rfl
      have hRestSum : step * step * (base * rest) +
          (step * step * (exponent * base ^ (exponent - 1)) + step * step * (step * rest)) =
          step * step * (base * rest + exponent * base ^ (exponent - 1) + step * rest) := by
        rw [Nat.mul_add, Nat.mul_add]
        omega
      rw [Nat.pow_succ, hRest]
      simp only [Nat.mul_add, Nat.add_mul, e1, e2, e3, e5, e6, hSimp, Nat.one_mul]
      omega

/-- If `fiveDepth ≥ 1`, then `(small + 5 ^ fiveDepth * unit) ^ exponent` agrees with
`small ^ exponent + exponent * small ^ (exponent - 1) * 5 ^ fiveDepth * unit`
modulo `5 ^ (fiveDepth + 1)`. -/
theorem pow_add_fivePow_firstOrder {fiveDepth : Nat} (hDepth : fiveDepth ≥ 1)
    (small unit exponent : Nat) :
    SameRemainder (5 ^ (fiveDepth + 1))
      ((small + 5 ^ fiveDepth * unit) ^ exponent)
      (small ^ exponent + exponent * small ^ (exponent - 1) * 5 ^ fiveDepth * unit) := by
  obtain ⟨rest, hRest⟩ := pow_add_firstOrder small (5 ^ fiveDepth * unit) exponent
  rw [hRest]
  have hSquare : 5 ^ fiveDepth * unit * (5 ^ fiveDepth * unit) * rest =
      5 ^ (fiveDepth + 1) * (5 ^ (fiveDepth - 1) * unit * unit * rest) := by
    have hPow : 5 ^ fiveDepth * 5 ^ fiveDepth = 5 ^ (fiveDepth + 1) * 5 ^ (fiveDepth - 1) := by
      rw [← Nat.pow_add, ← Nat.pow_add]
      congr 1
      omega
    calc 5 ^ fiveDepth * unit * (5 ^ fiveDepth * unit) * rest
        = (5 ^ fiveDepth * 5 ^ fiveDepth) * (unit * unit * rest) := by
          simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ = (5 ^ (fiveDepth + 1) * 5 ^ (fiveDepth - 1)) * (unit * unit * rest) := by rw [hPow]
      _ = 5 ^ (fiveDepth + 1) * (5 ^ (fiveDepth - 1) * unit * unit * rest) := by
          simp only [Nat.mul_assoc]
  rw [hSquare, Nat.mul_assoc (exponent * small ^ (exponent - 1)) (5 ^ fiveDepth) unit]
  exact sameRemainder_add_mul _ _ _

/-! ## Fifth powers raise the five-depth by exactly one -/

/-- Sort a product of two factors. -/
theorem mul_swap (x y : Nat) : x * y = y * x := Nat.mul_comm x y

theorem square_expansion (other step : Nat) :
    (other + step) ^ 2 = other ^ 2 + 2 * (other * step) + step ^ 2 := by
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.mul_add, Nat.add_mul, Nat.one_mul,
    mul_swap step other]
  omega

theorem cube_expansion (other step : Nat) :
    (other + step) ^ 3 = other ^ 3 + 3 * (other ^ 2 * step) + 3 * (other * step ^ 2) + step ^ 3 := by
  rw [Nat.pow_succ, square_expansion]
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.mul_add, Nat.add_mul, Nat.one_mul,
    mul_swap step other, Nat.mul_assoc, Nat.mul_left_comm,
    show (2:Nat) = 1 + 1 from rfl, show (3:Nat) = 1 + 1 + 1 from rfl,
    Nat.add_mul, Nat.one_mul]
  omega

theorem fourth_expansion (other step : Nat) :
    (other + step) ^ 4 =
      other ^ 4 + 4 * (other ^ 3 * step) + 6 * (other ^ 2 * step ^ 2) + 4 * (other * step ^ 3) + step ^ 4 := by
  rw [Nat.pow_succ, cube_expansion]
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.mul_add, Nat.add_mul, Nat.one_mul,
    mul_swap step other, Nat.mul_assoc, Nat.mul_left_comm,
    show (2:Nat) = 1 + 1 from rfl, show (3:Nat) = 1 + 1 + 1 from rfl, show (4:Nat) = 1 + 1 + 1 + 1 from rfl,
    show (6:Nat) = 1 + 1 + 1 + 1 + 1 + 1 from rfl,
    Nat.add_mul, Nat.one_mul]
  omega

theorem fifth_power_expansion (other step : Nat) :
    (other + step) ^ 5 =
      other ^ 5 + 5 * (other ^ 4 * step) + 10 * (other ^ 3 * step ^ 2) +
        10 * (other ^ 2 * step ^ 3) + 5 * (other * step ^ 4) + step ^ 5 := by
  rw [Nat.pow_succ, fourth_expansion]
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.mul_add, Nat.add_mul, Nat.one_mul,
    mul_swap step other, Nat.mul_assoc, Nat.mul_left_comm,
    show (2:Nat) = 1 + 1 from rfl, show (3:Nat) = 1 + 1 + 1 from rfl, show (4:Nat) = 1 + 1 + 1 + 1 from rfl,
    show (5:Nat) = 1 + 1 + 1 + 1 + 1 from rfl, show (6:Nat) = 1 + 1 + 1 + 1 + 1 + 1 from rfl,
    show (10:Nat) = 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 from rfl, Nat.add_mul, Nat.one_mul]
  omega

/-- The fifth-power sum form: `(other + step)^5 = other^5 + 5 * other^4 * step
+ 5 * step^2 * middle + step^5`. -/
theorem fifth_power_sum_split (other step : Nat) :
    ∃ middle,
      (other + step) ^ 5 =
        other ^ 5 + 5 * (other ^ 4 * step) + 5 * (step * step) * middle + step ^ 5 := by
  refine ⟨2 * other ^ 3 + 2 * (other ^ 2 * step) + other * step ^ 2, ?_⟩
  rw [fifth_power_expansion]
  have h1 : step ^ 2 = step * step := by rw [Nat.pow_succ, Nat.pow_one]
  have c1 : other ^ 3 * step ^ 2 = step * step * other ^ 3 := by rw [h1]; ac_rfl
  have c2 : other ^ 2 * step ^ 3 = step * step * (other ^ 2 * step) := by
    rw [show step ^ 3 = step * step * step by rw [Nat.pow_succ, h1]]; ac_rfl
  have c3 : other * step ^ 4 = step * step * (other * step ^ 2) := by
    rw [show step ^ 4 = step * step * step ^ 2 by rw [Nat.pow_succ, Nat.pow_succ, h1]; ac_rfl]; ac_rfl
  rw [c1, c2, c3]
  simp only [Nat.mul_add, Nat.add_mul,
    show (2:Nat) = 1 + 1 from rfl, show (5:Nat) = 1 + 1 + 1 + 1 + 1 from rfl,
    show (10:Nat) = 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 from rfl, Nat.add_mul, Nat.one_mul,
    Nat.mul_assoc]
  omega


/-- If the step is `5 ^ fiveDepth * unit` with `fiveDepth ≥ 1`, the fifth-power difference is
`5 ^ (fiveDepth + 1) * (other^4 * unit)` plus a multiple of `5 ^ (fiveDepth + 2)`. -/
theorem fifth_power_difference_fiveDepth {fiveDepth : Nat} (hDepth : fiveDepth ≥ 1)
    (other unit : Nat) :
    ∃ higher,
      (other + 5 ^ fiveDepth * unit) ^ 5 - other ^ 5 =
        5 ^ (fiveDepth + 1) * (other ^ 4 * unit) +
          5 ^ (fiveDepth + 2) * higher := by
  obtain ⟨middle, hMiddle⟩ := fifth_power_sum_split other (5 ^ fiveDepth * unit)
  refine ⟨5 ^ (fiveDepth - 1) * unit * unit * middle + 5 ^ (4 * fiveDepth - 2) * unit ^ 5, ?_⟩
  have hLead : 5 * (other ^ 4 * (5 ^ fiveDepth * unit)) = 5 ^ (fiveDepth + 1) * (other ^ 4 * unit) := by
    have hp : 5 * 5 ^ fiveDepth = 5 ^ (fiveDepth + 1) := (Nat.pow_succ' ).symm
    calc 5 * (other ^ 4 * (5 ^ fiveDepth * unit)) = (5 * 5 ^ fiveDepth) * (other ^ 4 * unit) := by ac_rfl
      _ = 5 ^ (fiveDepth + 1) * (other ^ 4 * unit) := by rw [hp]
  have hMid : 5 * (5 ^ fiveDepth * unit * (5 ^ fiveDepth * unit)) * middle =
      5 ^ (fiveDepth + 2) * (5 ^ (fiveDepth - 1) * unit * unit * middle) := by
    have hPow : 5 * (5 ^ fiveDepth * 5 ^ fiveDepth) =
        5 ^ (fiveDepth + 2) * 5 ^ (fiveDepth - 1) := by
      rw [← Nat.pow_add, ← Nat.pow_succ', ← Nat.pow_add]
      congr 1
      omega
    calc 5 * (5 ^ fiveDepth * unit * (5 ^ fiveDepth * unit)) * middle
        = (5 * (5 ^ fiveDepth * 5 ^ fiveDepth)) * (unit * unit * middle) := by ac_rfl
      _ = (5 ^ (fiveDepth + 2) * 5 ^ (fiveDepth - 1)) * (unit * unit * middle) := by rw [hPow]
      _ = 5 ^ (fiveDepth + 2) * (5 ^ (fiveDepth - 1) * unit * unit * middle) := by ac_rfl
  have hLast : (5 ^ fiveDepth * unit) ^ 5 =
      5 ^ (fiveDepth + 2) * (5 ^ (4 * fiveDepth - 2) * unit ^ 5) := by
    rw [Nat.mul_pow, ← Nat.pow_mul]
    have hPow : 5 ^ (fiveDepth * 5) = 5 ^ (fiveDepth + 2) * 5 ^ (4 * fiveDepth - 2) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [hPow]
    ac_rfl
  have hSum : (other + 5 ^ fiveDepth * unit) ^ 5 =
      other ^ 5 + (5 ^ (fiveDepth + 1) * (other ^ 4 * unit) +
        5 ^ (fiveDepth + 2) * (5 ^ (fiveDepth - 1) * unit * unit * middle +
          5 ^ (4 * fiveDepth - 2) * unit ^ 5)) := by
    rw [hMiddle, Nat.mul_add]
    have hAssoc : 5 * (5 ^ fiveDepth * unit * (5 ^ fiveDepth * unit)) * middle =
        5 * ((5 ^ fiveDepth * unit) * (5 ^ fiveDepth * unit)) * middle := rfl
    omega
  omega


/-- A number not divisible by five is coprime to five. -/
theorem coprime_five_of_not_dvd {value : Nat} (h : ¬ 5 ∣ value) : Nat.Coprime 5 value := by
  rw [Nat.coprime_iff_gcd_eq_one]
  apply Nat.gcd_eq_one_iff.mpr
  intro c hc5 hcv
  have hcLe : c ≤ 5 := Nat.le_of_dvd (by decide) hc5
  have hcPos : c ≥ 1 := Nat.pos_of_dvd_of_pos hc5 (by decide)
  by_cases h1 : c = 1
  · exact h1
  · exfalso
    have hc : c = 5 := by
      have hCases : c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by omega
      rcases hCases with h2 | h3 | h4 | h5
      · subst h2; have : 5 % 2 = 0 := Nat.mod_eq_zero_of_dvd hc5; omega
      · subst h3; have : 5 % 3 = 0 := Nat.mod_eq_zero_of_dvd hc5; omega
      · subst h4; have : 5 % 4 = 0 := Nat.mod_eq_zero_of_dvd hc5; omega
      · exact h5
    subst hc
    exact h hcv

/-- Cancelling a power of five from a divisibility. -/
theorem fivePow_dvd_of_mul_dvd {fiveDepth factor value : Nat}
    (h : 5 ^ fiveDepth * factor ∣ 5 ^ fiveDepth * value) : factor ∣ value := by
  obtain ⟨q, hq⟩ := h
  refine ⟨q, ?_⟩
  have hPos : 0 < 5 ^ fiveDepth := Nat.pow_pos (by decide)
  have : 5 ^ fiveDepth * (factor * q) = 5 ^ fiveDepth * value := by
    rw [← Nat.mul_assoc]
    exact hq.symm
  exact (Nat.eq_of_mul_eq_mul_left hPos this).symm

/-- If `fiveDepth ≥ 1`, and `5` divides neither `other` nor `unit`, then the fifth-power difference
between `other + 5^fiveDepth * unit` and `other` is divisible by `5^(fiveDepth+1)`
but not by `5^(fiveDepth+2)`. -/
theorem fifth_power_difference_exact {fiveDepth : Nat} (hDepth : fiveDepth ≥ 1)
    {other unit : Nat} (hOther : ¬ 5 ∣ other) (hUnit : ¬ 5 ∣ unit) :
    5 ^ (fiveDepth + 1) ∣ (other + 5 ^ fiveDepth * unit) ^ 5 - other ^ 5 ∧
    ¬ 5 ^ (fiveDepth + 2) ∣ (other + 5 ^ fiveDepth * unit) ^ 5 - other ^ 5 := by
  obtain ⟨higher, hHigher⟩ := fifth_power_difference_fiveDepth hDepth other unit
  constructor
  · rw [hHigher]
    refine Nat.dvd_add ⟨other ^ 4 * unit, rfl⟩ ⟨5 * higher, ?_⟩
    have hp : 5 ^ (fiveDepth + 2) = 5 ^ (fiveDepth + 1) * 5 := (Nat.pow_succ _ _).symm
    rw [hp, Nat.mul_assoc]
  · intro hDvd
    rw [hHigher] at hDvd
    have hSecond : 5 ^ (fiveDepth + 2) ∣ 5 ^ (fiveDepth + 2) * higher := ⟨_, rfl⟩
    have hFirst : 5 ^ (fiveDepth + 2) ∣ 5 ^ (fiveDepth + 1) * (other ^ 4 * unit) :=
      (Nat.dvd_add_iff_left hSecond).mpr hDvd
    have hRewrite : 5 ^ (fiveDepth + 2) = 5 ^ (fiveDepth + 1) * 5 := (Nat.pow_succ _ _).symm
    rw [hRewrite] at hFirst
    have hCancel : 5 ∣ other ^ 4 * unit := fivePow_dvd_of_mul_dvd hFirst
    have hCopOther : Nat.Coprime 5 (other ^ 4) := (coprime_five_of_not_dvd hOther).pow_right 4
    have hUnitDvd : 5 ∣ unit := Nat.Coprime.dvd_of_dvd_mul_left hCopOther hCancel
    exact hUnit hUnitDvd


/-! ## Five-depth of `9^count - 4^count` -/

/-- A difference divisible by `5^depth` but not by `5^(depth+1)` has the form `5^depth * unit`
with `unit` not divisible by five. -/
theorem exists_unit_of_exact_depth {depth difference : Nat}
    (hDvd : 5 ^ depth ∣ difference) (hNot : ¬ 5 ^ (depth + 1) ∣ difference) :
    ∃ unit, difference = 5 ^ depth * unit ∧ ¬ 5 ∣ unit := by
  obtain ⟨unit, hUnit⟩ := hDvd
  refine ⟨unit, hUnit, ?_⟩
  intro hFive
  obtain ⟨q, hq⟩ := hFive
  apply hNot
  refine ⟨q, ?_⟩
  rw [hUnit, hq, Nat.pow_succ]
  ac_rfl

/-- Five does not divide a power of four. -/
theorem four_pow_not_dvd_five (exponent : Nat) : ¬ 5 ∣ 4 ^ exponent := by
  intro h
  exact four_pow_not_div_five exponent (Nat.mod_eq_zero_of_dvd h)

/-- Five does not divide a power of nine. -/
theorem nine_pow_not_dvd_five (exponent : Nat) : ¬ 5 ∣ 9 ^ exponent := by
  intro h
  have hCop : Nat.Coprime 5 9 := by decide
  have hCopPow : Nat.Coprime 5 (9 ^ exponent) := hCop.pow_right exponent
  have : 5 ∣ 1 := by
    have hg := Nat.dvd_gcd (Nat.dvd_refl 5) h
    rw [Nat.coprime_iff_gcd_eq_one.mp hCopPow] at hg
    exact hg
  omega

/-- Raising both bases to the fifth power raises the exact five-depth of their difference by one. -/
theorem fifth_power_exact_depth_step {depth : Nat} (hDepth : depth ≥ 1) {base other : Nat}
    (hLe : other ≤ base) (hOther : ¬ 5 ∣ other)
    (hDvd : 5 ^ depth ∣ base - other) (hNot : ¬ 5 ^ (depth + 1) ∣ base - other) :
    5 ^ (depth + 1) ∣ base ^ 5 - other ^ 5 ∧ ¬ 5 ^ (depth + 2) ∣ base ^ 5 - other ^ 5 := by
  obtain ⟨unit, hUnit, hUnitNot⟩ := exists_unit_of_exact_depth hDvd hNot
  have hBase : base = other + 5 ^ depth * unit := by omega
  rw [hBase]
  exact fifth_power_difference_exact hDepth hOther hUnitNot

/-- For every `level`, the difference `(9^s)^(5^level) - (4^s)^(5^level)` is divisible by
`5^(level+1)` but not by `5^(level+2)`, when `s ≥ 1` and five does not divide `s`. -/
theorem nine_four_fifth_iterate_exact {s : Nat} (hS : s ≥ 1) (hNot : s % 5 ≠ 0) :
    ∀ level,
      5 ^ (level + 1) ∣ (9 ^ s) ^ (5 ^ level) - (4 ^ s) ^ (5 ^ level) ∧
      ¬ 5 ^ (level + 2) ∣ (9 ^ s) ^ (5 ^ level) - (4 ^ s) ^ (5 ^ level) := by
  intro level
  induction level with
  | zero =>
    simp only [Nat.pow_zero, Nat.pow_one, Nat.zero_add]
    constructor
    · simpa using nine_pow_sub_four_pow_div_five hS
    · have := nine_pow_sub_four_pow_not_div_twentyfive hS hNot
      simpa using this
  | succ level ih =>
    have hLe : (4 ^ s) ^ (5 ^ level) ≤ (9 ^ s) ^ (5 ^ level) :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left (by decide) _) _
    have hOther : ¬ 5 ∣ (4 ^ s) ^ (5 ^ level) := by
      rw [← Nat.pow_mul]
      exact four_pow_not_dvd_five _
    have hStep := fifth_power_exact_depth_step (depth := level + 1) (by omega) hLe hOther ih.1 ih.2
    have hPowB : ((9 ^ s) ^ (5 ^ level)) ^ 5 = (9 ^ s) ^ (5 ^ (level + 1)) := by
      rw [← Nat.pow_mul, Nat.pow_succ]
    have hPowO : ((4 ^ s) ^ (5 ^ level)) ^ 5 = (4 ^ s) ^ (5 ^ (level + 1)) := by
      rw [← Nat.pow_mul, Nat.pow_succ]
    rw [hPowB, hPowO] at hStep
    exact hStep

/-- Every positive count splits as `5^level * s` with five not dividing `s`. -/
theorem exists_five_free_factor {count : Nat} (hCount : count ≥ 1) :
    ∃ level s, count = 5 ^ level * s ∧ s ≥ 1 ∧ s % 5 ≠ 0 := by
  induction count using Nat.strongRecOn with
  | ind count ih =>
    by_cases hDiv : count % 5 = 0
    · have hDvd : 5 ∣ count := Nat.dvd_of_mod_eq_zero hDiv
      obtain ⟨smaller, hSmaller⟩ := hDvd
      have hSmallPos : smaller ≥ 1 := by
        rcases Nat.eq_zero_or_pos smaller with h0 | h0
        · subst h0; omega
        · exact h0
      have hLt : smaller < count := by omega
      obtain ⟨level, s, hs, hsPos, hsNot⟩ := ih smaller hLt hSmallPos
      refine ⟨level + 1, s, ?_, hsPos, hsNot⟩
      rw [hSmaller, hs, Nat.pow_succ']
      ac_rfl
    · exact ⟨0, count, by simp, hCount, hDiv⟩


/-- Lifting the five-depth: for `count ≥ 1` and `fiveDepth ≥ 1`,
`5^fiveDepth` divides `9^count - 4^count` exactly when `5^(fiveDepth-1)` divides `count`. -/
theorem nine_four_difference_dvd_iff {count fiveDepth : Nat}
    (hCount : count ≥ 1) (hDepth : fiveDepth ≥ 1) :
    5 ^ fiveDepth ∣ 9 ^ count - 4 ^ count ↔ 5 ^ (fiveDepth - 1) ∣ count := by
  obtain ⟨level, s, hSplit, hS, hNot⟩ := exists_five_free_factor hCount
  have hExact := nine_four_fifth_iterate_exact hS hNot level
  have hB : (9 ^ s) ^ (5 ^ level) = 9 ^ count := by
    rw [← Nat.pow_mul, hSplit, Nat.mul_comm]
  have hO : (4 ^ s) ^ (5 ^ level) = 4 ^ count := by
    rw [← Nat.pow_mul, hSplit, Nat.mul_comm]
  rw [hB, hO] at hExact
  constructor
  · intro hDvd
    -- if fiveDepth ≤ level+1, then 5^(fiveDepth-1) divides 5^level, hence count
    by_cases hLe : fiveDepth ≤ level + 1
    · have hPow : 5 ^ (fiveDepth - 1) ∣ 5 ^ level :=
        Nat.pow_dvd_pow 5 (by omega)
      rw [hSplit]
      exact Nat.dvd_mul_right_of_dvd hPow _
    · -- fiveDepth ≥ level+2, so 5^(level+2) divides the difference, contradiction
      exfalso
      have hBig : 5 ^ (level + 2) ∣ 9 ^ count - 4 ^ count :=
        Nat.dvd_trans (Nat.pow_dvd_pow 5 (by omega)) hDvd
      exact hExact.2 hBig
  · intro hDvd
    -- 5^(fiveDepth-1) ∣ count = 5^level * s, and 5 ∤ s, so fiveDepth - 1 ≤ level
    have hLevel : fiveDepth - 1 ≤ level := by
      by_cases hLe : fiveDepth - 1 ≤ level
      · exact hLe
      · exfalso
        have hDivS : 5 ∣ s := by
          have hPow : 5 ^ (level + 1) ∣ 5 ^ (fiveDepth - 1) := Nat.pow_dvd_pow 5 (by omega)
          have hCountDvd : 5 ^ (level + 1) ∣ count := Nat.dvd_trans hPow hDvd
          rw [hSplit, Nat.pow_succ] at hCountDvd
          -- 5^level * 5 ∣ 5^level * s
          have : 5 ^ level * 5 ∣ 5 ^ level * s := hCountDvd
          exact fivePow_dvd_of_mul_dvd this
        exact hNot (Nat.mod_eq_zero_of_dvd hDivS)
    have hPow : 5 ^ fiveDepth ∣ 5 ^ (level + 1) := Nat.pow_dvd_pow 5 (by omega)
    exact Nat.dvd_trans hPow hExact.1


/-! ## The spacing of red lengths: powers of two and three agree -/

/-- Agreement of the two sides is inherited by smaller five-depths. -/
theorem slopeSidesAgree_of_le {small big greenCount redLength : Nat} (hLe : small ≤ big)
    (h : SlopeSidesAgree big greenCount redLength) : SlopeSidesAgree small greenCount redLength :=
  sameRemainder_of_dvd (Nat.pow_dvd_pow 5 hLe) h

theorem two_pow_even (half : Nat) : 2 ^ (2 * half) = 4 ^ half := by
  rw [Nat.pow_mul]

theorem three_pow_even (half : Nat) : 3 ^ (2 * half) = 9 ^ half := by
  rw [Nat.pow_mul]

/-- For an odd exponent, powers of two and three disagree modulo five. -/
theorem two_pow_three_pow_odd_mod_five (exponent : Nat) (hOdd : exponent % 2 = 1) :
    2 ^ exponent % 5 ≠ 3 ^ exponent % 5 := by
  have hTwo : ∀ e, 2 ^ e % 5 = [1, 2, 4, 3][e % 4]! := by
    intro e
    induction e with
    | zero => decide
    | succ e ih =>
      rw [Nat.pow_succ, Nat.mul_mod, ih]
      have : e % 4 = 0 ∨ e % 4 = 1 ∨ e % 4 = 2 ∨ e % 4 = 3 := by omega
      rcases this with h | h | h | h <;> simp [h, Nat.add_mod]
  have hThree : ∀ e, 3 ^ e % 5 = [1, 3, 4, 2][e % 4]! := by
    intro e
    induction e with
    | zero => decide
    | succ e ih =>
      rw [Nat.pow_succ, Nat.mul_mod, ih]
      have : e % 4 = 0 ∨ e % 4 = 1 ∨ e % 4 = 2 ∨ e % 4 = 3 := by omega
      rcases this with h | h | h | h <;> simp [h, Nat.add_mod]
  rw [hTwo, hThree]
  have : exponent % 4 = 1 ∨ exponent % 4 = 3 := by omega
  rcases this with h | h <;> simp [h]


/-- Same remainder is the same as divisibility of the difference, in either order. -/
theorem sameRemainder_iff_dvd_difference {modulus left right : Nat} (_hMod : modulus ≥ 1) :
    SameRemainder modulus left right ↔
      (right ≤ left ∧ modulus ∣ left - right) ∨ (left ≤ right ∧ modulus ∣ right - left) := by
  constructor
  · intro h
    rcases Nat.le_total right left with hLe | hLe
    · exact Or.inl ⟨hLe, dvd_sub_of_mod_eq h hLe⟩
    · exact Or.inr ⟨hLe, dvd_sub_of_mod_eq (Eq.symm h) hLe⟩
  · intro h
    rcases h with ⟨hLe, hDvd⟩ | ⟨hLe, hDvd⟩
    · exact mod_eq_of_dvd_sub hDvd hLe
    · exact Eq.symm (mod_eq_of_dvd_sub hDvd hLe)

/-- Powers of two and three with the same exponent agree modulo `5^fiveDepth`
exactly when the ladder spacing `2 * 5^(fiveDepth-1)` divides the exponent. -/
theorem two_pow_agree_three_pow_iff {fiveDepth exponent : Nat} (hDepth : fiveDepth ≥ 1) :
    SameRemainder (5 ^ fiveDepth) (2 ^ exponent) (3 ^ exponent) ↔
      ladderSpacing fiveDepth ∣ exponent := by
  constructor
  · intro h
    have hFive : SameRemainder 5 (2 ^ exponent) (3 ^ exponent) :=
      sameRemainder_of_dvd (by simpa using Nat.pow_dvd_pow 5 hDepth) h
    have hEven : exponent % 2 = 0 := by
      by_cases hE : exponent % 2 = 0
      · exact hE
      · exfalso
        have hOdd : exponent % 2 = 1 := by omega
        exact two_pow_three_pow_odd_mod_five exponent hOdd hFive
    obtain ⟨half, hHalf⟩ : ∃ half, exponent = 2 * half := ⟨exponent / 2, by omega⟩
    rw [hHalf, two_pow_even, three_pow_even] at h
    have hLe : 4 ^ half ≤ 9 ^ half := Nat.pow_le_pow_left (by decide) _
    have hDiff : 5 ^ fiveDepth ∣ 9 ^ half - 4 ^ half := dvd_sub_of_mod_eq (Eq.symm h) hLe
    unfold ladderSpacing
    rw [hHalf]
    by_cases hHalfZero : half = 0
    · subst hHalfZero
      exact ⟨0, by simp⟩
    · have hHalfPos : half ≥ 1 := by omega
      have hDvdHalf : 5 ^ (fiveDepth - 1) ∣ half :=
        (nine_four_difference_dvd_iff hHalfPos hDepth).mp hDiff
      obtain ⟨q, hq⟩ := hDvdHalf
      exact ⟨q, by rw [hq]; ac_rfl⟩
  · intro hDvd
    unfold ladderSpacing at hDvd
    obtain ⟨q, hq⟩ := hDvd
    have hEven : exponent = 2 * (5 ^ (fiveDepth - 1) * q) := by
      rw [hq]; ac_rfl
    rw [hEven, two_pow_even, three_pow_even]
    by_cases hQ : 5 ^ (fiveDepth - 1) * q = 0
    · rw [hQ]
      rfl
    · have hPos : 5 ^ (fiveDepth - 1) * q ≥ 1 := by omega
      have hDiff : 5 ^ fiveDepth ∣ 9 ^ (5 ^ (fiveDepth - 1) * q) - 4 ^ (5 ^ (fiveDepth - 1) * q) :=
        (nine_four_difference_dvd_iff hPos hDepth).mpr ⟨q, rfl⟩
      have hLe : 4 ^ (5 ^ (fiveDepth - 1) * q) ≤ 9 ^ (5 ^ (fiveDepth - 1) * q) :=
        Nat.pow_le_pow_left (by decide) _
      exact Eq.symm (mod_eq_of_dvd_sub hDiff hLe)


/-- If a red length makes the two sides agree, then a longer red length does so exactly when
the added length makes a power of two agree with the same power of three. -/
theorem slopeSidesAgree_add_iff {fiveDepth greenCount redLength extra : Nat}
    (hBase : SlopeSidesAgree fiveDepth greenCount redLength) :
    SlopeSidesAgree fiveDepth greenCount (redLength + extra) ↔
      SameRemainder (5 ^ fiveDepth) (2 ^ extra) (3 ^ extra) := by
  unfold SlopeSidesAgree at *
  rw [slopeLeftSide_add, slopeRightSide_add]
  have hRightCop : Nat.Coprime (5 ^ fiveDepth) (slopeRightSide greenCount redLength) := by
    unfold slopeRightSide
    exact (five_pow_coprime_three fiveDepth).pow_right _
  constructor
  · intro h
    -- left * 2^extra ≡ right * 3^extra, and left ≡ right
    have hLeft : SameRemainder (5 ^ fiveDepth)
        (slopeLeftSide greenCount redLength * 2 ^ extra)
        (slopeRightSide greenCount redLength * 2 ^ extra) :=
      SameRemainder.mul hBase (SameRemainder.refl _ _)
    have hMid : SameRemainder (5 ^ fiveDepth)
        (slopeRightSide greenCount redLength * 2 ^ extra)
        (slopeRightSide greenCount redLength * 3 ^ extra) :=
      SameRemainder.trans (SameRemainder.symm hLeft) h
    exact sameRemainder_cancel hRightCop hMid

  · intro h
    have hLeft : SameRemainder (5 ^ fiveDepth)
        (slopeLeftSide greenCount redLength * 2 ^ extra)
        (slopeRightSide greenCount redLength * 2 ^ extra) :=
      SameRemainder.mul hBase (SameRemainder.refl _ _)
    have hRight : SameRemainder (5 ^ fiveDepth)
        (slopeRightSide greenCount redLength * 2 ^ extra)
        (slopeRightSide greenCount redLength * 3 ^ extra) :=
      SameRemainder.mul (SameRemainder.refl _ _) h
    exact SameRemainder.trans hLeft hRight

/-- Two red lengths that both make the sides agree differ by a multiple of the ladder spacing. -/
theorem slopeSidesAgree_difference {fiveDepth greenCount first second : Nat}
    (hDepth : fiveDepth ≥ 1)
    (hFirst : SlopeSidesAgree fiveDepth greenCount first)
    (hSecond : SlopeSidesAgree fiveDepth greenCount second) :
    first % ladderSpacing fiveDepth = second % ladderSpacing fiveDepth := by
  rcases Nat.le_total first second with hLe | hLe
  · have hShift : SlopeSidesAgree fiveDepth greenCount (first + (second - first)) := by
      rw [Nat.add_sub_cancel' hLe]
      exact hSecond
    have hAgree := (slopeSidesAgree_add_iff hFirst).mp hShift
    have hDvd : ladderSpacing fiveDepth ∣ second - first :=
      (two_pow_agree_three_pow_iff hDepth).mp hAgree
    exact Eq.symm (mod_eq_of_dvd_sub hDvd hLe)
  · have hShift : SlopeSidesAgree fiveDepth greenCount (second + (first - second)) := by
      rw [Nat.add_sub_cancel' hLe]
      exact hFirst
    have hAgree := (slopeSidesAgree_add_iff hSecond).mp hShift
    have hDvd : ladderSpacing fiveDepth ∣ first - second :=
      (two_pow_agree_three_pow_iff hDepth).mp hAgree
    exact mod_eq_of_dvd_sub hDvd hLe

/-- Adding a multiple of the ladder spacing keeps agreement of the two sides. -/
theorem slopeSidesAgree_add_multiple {fiveDepth greenCount redLength multiple : Nat}
    (hDepth : fiveDepth ≥ 1)
    (hBase : SlopeSidesAgree fiveDepth greenCount redLength) :
    SlopeSidesAgree fiveDepth greenCount (redLength + ladderSpacing fiveDepth * multiple) := by
  apply (slopeSidesAgree_add_iff hBase).mpr
  exact (two_pow_agree_three_pow_iff hDepth).mpr ⟨multiple, rfl⟩


/-! ## Base five-depth: modulo five -/

theorem two_pow_mod_five (exponent : Nat) : 2 ^ exponent % 5 = [1, 2, 4, 3][exponent % 4]! := by
  induction exponent with
  | zero => decide
  | succ exponent ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]
    have : exponent % 4 = 0 ∨ exponent % 4 = 1 ∨ exponent % 4 = 2 ∨ exponent % 4 = 3 := by omega
    rcases this with h | h | h | h <;> simp [h, Nat.add_mod]

theorem three_pow_mod_five (exponent : Nat) : 3 ^ exponent % 5 = [1, 3, 4, 2][exponent % 4]! := by
  induction exponent with
  | zero => decide
  | succ exponent ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]
    have : exponent % 4 = 0 ∨ exponent % 4 = 1 ∨ exponent % 4 = 2 ∨ exponent % 4 = 3 := by omega
    rcases this with h | h | h | h <;> simp [h, Nat.add_mod]

/-- At five-depth one, an even green count gives a red length whose two sides agree modulo five. -/
theorem slopeSidesAgree_one_exists_of_even {greenCount : Nat} (hEven : greenCount % 2 = 0) :
    ∃ redLength, SlopeSidesAgree 1 greenCount redLength := by
  unfold SlopeSidesAgree slopeLeftSide slopeRightSide SameRemainder
  simp only [Nat.pow_one]
  by_cases hFour : greenCount % 4 = 0
  · refine ⟨1, ?_⟩
    rw [two_pow_mod_five, three_pow_mod_five]
    have hL : (2 * greenCount + 1 + 2) % 4 = 3 := by omega
    have hR : (greenCount + 1) % 4 = 1 := by omega
    rw [hL, hR]
    decide
  · refine ⟨0, ?_⟩
    rw [two_pow_mod_five, three_pow_mod_five]
    have hL : (2 * greenCount + 0 + 2) % 4 = 2 := by omega
    have hR : (greenCount + 0) % 4 = 2 := by omega
    rw [hL, hR]
    decide

/-- At five-depth one, an odd green count never makes the two sides agree modulo five. -/
theorem slopeSidesAgree_one_none_of_odd {greenCount redLength : Nat} (hOdd : greenCount % 2 = 1) :
    ¬ SlopeSidesAgree 1 greenCount redLength := by
  unfold SlopeSidesAgree slopeLeftSide slopeRightSide SameRemainder
  simp only [Nat.pow_one]
  rw [two_pow_mod_five, three_pow_mod_five]
  have hL : (2 * greenCount + redLength + 2) % 4 = redLength % 4 := by omega
  rw [hL]
  have h1 : redLength % 4 = 0 ∨ redLength % 4 = 1 ∨ redLength % 4 = 2 ∨ redLength % 4 = 3 := by omega
  have h2 : (greenCount + redLength) % 4 = (greenCount % 4 + redLength % 4) % 4 := Nat.add_mod _ _ _
  rw [h2]
  have h3 : greenCount % 4 = 1 ∨ greenCount % 4 = 3 := by omega
  rcases h1 with h | h | h | h <;> rcases h3 with g | g <;> simp [h, g]


/-! ## Lifting a solution to the next five-depth -/

/-- The spacing step at a five-depth raises two and three to powers whose difference has
exact five-depth equal to that five-depth. -/
theorem spacing_step_difference {fiveDepth : Nat} (hDepth : fiveDepth ≥ 1) :
    ∃ unit, 3 ^ ladderSpacing fiveDepth = 2 ^ ladderSpacing fiveDepth + 5 ^ fiveDepth * unit ∧
      ¬ 5 ∣ unit := by
  have hEven : ladderSpacing fiveDepth = 2 * 5 ^ (fiveDepth - 1) := rfl
  have hTwo : 2 ^ ladderSpacing fiveDepth = 4 ^ (5 ^ (fiveDepth - 1)) := by
    rw [hEven, two_pow_even]
  have hThree : 3 ^ ladderSpacing fiveDepth = 9 ^ (5 ^ (fiveDepth - 1)) := by
    rw [hEven, three_pow_even]
  have hTPos : 5 ^ (fiveDepth - 1) ≥ 1 := Nat.pow_pos (by decide)
  have hDvd : 5 ^ fiveDepth ∣ 9 ^ (5 ^ (fiveDepth - 1)) - 4 ^ (5 ^ (fiveDepth - 1)) :=
    (nine_four_difference_dvd_iff hTPos hDepth).mpr ⟨1, by simp⟩
  have hNot : ¬ 5 ^ (fiveDepth + 1) ∣ 9 ^ (5 ^ (fiveDepth - 1)) - 4 ^ (5 ^ (fiveDepth - 1)) := by
    intro h
    have hDiv := (nine_four_difference_dvd_iff hTPos (by omega)).mp h
    rw [show fiveDepth + 1 - 1 = fiveDepth by omega] at hDiv
    have hLe : 5 ^ fiveDepth ≤ 5 ^ (fiveDepth - 1) := Nat.le_of_dvd hTPos hDiv
    have hLt : 5 ^ (fiveDepth - 1) < 5 ^ fiveDepth :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  obtain ⟨unit, hUnit, hUnitNot⟩ := exists_unit_of_exact_depth hDvd hNot
  refine ⟨unit, ?_, hUnitNot⟩
  have hLe : 4 ^ (5 ^ (fiveDepth - 1)) ≤ 9 ^ (5 ^ (fiveDepth - 1)) := Nat.pow_le_pow_left (by decide) _
  rw [hTwo, hThree]
  omega

/-- Cancelling a factor of the modulus from a same-remainder statement. -/
theorem sameRemainder_cancel_modulus {modulus factor left right : Nat} (hFactor : factor ≥ 1)
    (h : SameRemainder (factor * modulus) (factor * left) (factor * right)) :
    SameRemainder modulus left right := by
  unfold SameRemainder at *
  -- use divisibility of differences
  rcases Nat.le_total right left with hLe | hLe
  · have hLe' : factor * right ≤ factor * left := Nat.mul_le_mul_left factor hLe
    have hDvd : factor * modulus ∣ factor * left - factor * right := dvd_sub_of_mod_eq h hLe'
    rw [← Nat.mul_sub_left_distrib] at hDvd
    obtain ⟨q, hq⟩ := hDvd
    have hEq : factor * (left - right) = factor * (modulus * q) := by
      rw [hq, Nat.mul_assoc]
    have hCancel : left - right = modulus * q := Nat.eq_of_mul_eq_mul_left hFactor hEq
    exact mod_eq_of_dvd_sub ⟨q, hCancel⟩ hLe
  · have hLe' : factor * left ≤ factor * right := Nat.mul_le_mul_left factor hLe
    have hDvd : factor * modulus ∣ factor * right - factor * left := dvd_sub_of_mod_eq (Eq.symm h) hLe'
    rw [← Nat.mul_sub_left_distrib] at hDvd
    obtain ⟨q, hq⟩ := hDvd
    have hEq : factor * (right - left) = factor * (modulus * q) := by
      rw [hq, Nat.mul_assoc]
    have hCancel : right - left = modulus * q := Nat.eq_of_mul_eq_mul_left hFactor hEq
    exact Eq.symm (mod_eq_of_dvd_sub ⟨q, hCancel⟩ hLe)


/-- Multiplying a same-remainder statement by a factor, raising the modulus by that factor. -/
theorem sameRemainder_mul_modulus {modulus factor left right : Nat}
    (h : SameRemainder modulus left right) :
    SameRemainder (factor * modulus) (factor * left) (factor * right) := by
  unfold SameRemainder at *
  rcases Nat.le_total right left with hLe | hLe
  · have hDvd : modulus ∣ left - right := dvd_sub_of_mod_eq h hLe
    obtain ⟨q, hq⟩ := hDvd
    have hLe' : factor * right ≤ factor * left := Nat.mul_le_mul_left factor hLe
    have hDiff : factor * left - factor * right = (factor * modulus) * q := by
      rw [← Nat.mul_sub_left_distrib, hq]
      ac_rfl
    exact mod_eq_of_dvd_sub ⟨q, hDiff⟩ hLe'
  · have hDvd : modulus ∣ right - left := dvd_sub_of_mod_eq (Eq.symm h) hLe
    obtain ⟨q, hq⟩ := hDvd
    have hLe' : factor * left ≤ factor * right := Nat.mul_le_mul_left factor hLe
    have hDiff : factor * right - factor * left = (factor * modulus) * q := by
      rw [← Nat.mul_sub_left_distrib, hq]
      ac_rfl
    exact Eq.symm (mod_eq_of_dvd_sub ⟨q, hDiff⟩ hLe')

/-- Adding the same amount to both sides preserves a same-remainder statement. -/
theorem sameRemainder_add_left {modulus left right amount : Nat}
    (h : SameRemainder modulus left right) :
    SameRemainder modulus (left + amount) (right + amount) :=
  SameRemainder.add h (SameRemainder.refl _ _)

/-- The power `2 ^ ladderSpacing` leaves remainder four modulo five, for five-depth at least one. -/
theorem two_pow_ladderSpacing_mod_five {fiveDepth : Nat} (_hDepth : fiveDepth ≥ 1) :
    2 ^ ladderSpacing fiveDepth % 5 = 4 := by
  rw [two_pow_mod_five]
  have hEven : ladderSpacing fiveDepth = 2 * 5 ^ (fiveDepth - 1) := rfl
  have hOdd : 5 ^ (fiveDepth - 1) % 4 = 1 := by
    have : ∀ n, 5 ^ n % 4 = 1 := by
      intro n
      induction n with
      | zero => decide
      | succ n ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
    exact this _
  have : ladderSpacing fiveDepth % 4 = 2 := by
    rw [hEven, Nat.mul_mod, hOdd]
  rw [this]
  decide



/-- Cancelling a common added amount from a same-remainder statement. -/
theorem sameRemainder_cancel_add {modulus amount left right : Nat}
    (h : SameRemainder modulus (amount + left) (amount + right)) :
    SameRemainder modulus left right := by
  unfold SameRemainder at *
  rcases Nat.le_total right left with hLe | hLe
  · have hLe' : amount + right ≤ amount + left := by omega
    have hDvd : modulus ∣ (amount + left) - (amount + right) := dvd_sub_of_mod_eq h hLe'
    have : (amount + left) - (amount + right) = left - right := by omega
    rw [this] at hDvd
    exact mod_eq_of_dvd_sub hDvd hLe
  · have hLe' : amount + left ≤ amount + right := by omega
    have hDvd : modulus ∣ (amount + right) - (amount + left) := dvd_sub_of_mod_eq (Eq.symm h) hLe'
    have : (amount + right) - (amount + left) = right - left := by omega
    rw [this] at hDvd
    exact Eq.symm (mod_eq_of_dvd_sub hDvd hLe)

/-- Powers of the spacing step, modulo five: `(2 ^ ladderSpacing) ^ e` leaves remainder `4 ^ e`. -/
theorem spacing_power_mod_five {fiveDepth : Nat} (hDepth : fiveDepth ≥ 1) (exponent : Nat) :
    (2 ^ ladderSpacing fiveDepth) ^ exponent % 5 = 4 ^ exponent % 5 := by
  have h := sameRemainder_pow (modulus := 5) (left := 2 ^ ladderSpacing fiveDepth) (right := 4) (two_pow_ladderSpacing_mod_five hDepth) exponent
  exact h


/-- Criterion for a lifted candidate with positive lift, reduced modulo five. -/
theorem lifted_candidate_criterion {fiveDepth : Nat} (hDepth : fiveDepth ≥ 1)
    {left right unit lift : Nat}
    (hAgree : SameRemainder (5 ^ fiveDepth) left right)
    (hStep : 3 ^ ladderSpacing fiveDepth = 2 ^ ladderSpacing fiveDepth + 5 ^ fiveDepth * unit)
    (hLiftPos : lift ≥ 1) :
    SameRemainder (5 ^ (fiveDepth + 1))
        (left * 2 ^ (lift * ladderSpacing fiveDepth))
        (right * 3 ^ (lift * ladderSpacing fiveDepth)) ↔
      SameRemainder 5 (4 * (left / 5 ^ fiveDepth))
        (lift * (right * unit) + 4 * (right / 5 ^ fiveDepth)) := by
  have hPow3 : 3 ^ (lift * ladderSpacing fiveDepth) =
      (2 ^ ladderSpacing fiveDepth + 5 ^ fiveDepth * unit) ^ lift := by
    rw [← hStep, ← Nat.pow_mul, Nat.mul_comm]
  have hPow2 : 2 ^ (lift * ladderSpacing fiveDepth) = (2 ^ ladderSpacing fiveDepth) ^ lift := by
    rw [← Nat.pow_mul, Nat.mul_comm]
  have hFirst := pow_add_fivePow_firstOrder hDepth (2 ^ ladderSpacing fiveDepth) unit lift
  rw [← hPow3, ← hPow2] at hFirst
  have hBalance := sameRemainder_balance hAgree
  -- abbreviations
  let spacingPower := 2 ^ (lift * ladderSpacing fiveDepth)
  let lowerPower := (2 ^ ladderSpacing fiveDepth) ^ (lift - 1)
  let added := lift * lowerPower * 5 ^ fiveDepth * unit
  have hRightFirst : SameRemainder (5 ^ (fiveDepth + 1))
      (right * 3 ^ (lift * ladderSpacing fiveDepth))
      (right * spacingPower + right * added) := by
    have := SameRemainder.mul (SameRemainder.refl (5 ^ (fiveDepth + 1)) right) hFirst
    rw [Nat.mul_add] at this
    exact this
  -- balance multiplied by the spacing power
  have hBalP : left * spacingPower + 5 ^ fiveDepth * (right / 5 ^ fiveDepth) * spacingPower =
      right * spacingPower + 5 ^ fiveDepth * (left / 5 ^ fiveDepth) * spacingPower := by
    have := congrArg (· * spacingPower) hBalance
    simp only [Nat.add_mul] at this
    simpa [Nat.mul_assoc] using this
  have hBigFactor : 5 ^ (fiveDepth + 1) = 5 ^ fiveDepth * 5 := Nat.pow_succ _ _
  constructor
  · intro hCand
    have hComb : SameRemainder (5 ^ (fiveDepth + 1)) (left * spacingPower)
        (right * spacingPower + right * added) :=
      SameRemainder.trans hCand hRightFirst
    have hAdded : SameRemainder (5 ^ (fiveDepth + 1))
        (left * spacingPower + 5 ^ fiveDepth * (right / 5 ^ fiveDepth) * spacingPower)
        (right * spacingPower + right * added + 5 ^ fiveDepth * (right / 5 ^ fiveDepth) * spacingPower) :=
      sameRemainder_add_left hComb
    rw [hBalP] at hAdded
    have hAdded' : SameRemainder (5 ^ (fiveDepth + 1))
        (right * spacingPower + 5 ^ fiveDepth * (left / 5 ^ fiveDepth) * spacingPower)
        (right * spacingPower +
          (right * added + 5 ^ fiveDepth * (right / 5 ^ fiveDepth) * spacingPower)) := by
      simpa [Nat.add_assoc] using hAdded
    have hCancel := sameRemainder_cancel_add hAdded'
    -- now divide by 5^fiveDepth
    have hScaled : SameRemainder (5 ^ fiveDepth * 5)
        (5 ^ fiveDepth * ((left / 5 ^ fiveDepth) * spacingPower))
        (5 ^ fiveDepth * (right * (lift * lowerPower * unit) +
          (right / 5 ^ fiveDepth) * spacingPower)) := by
      rw [← hBigFactor]
      have e1 : 5 ^ fiveDepth * (left / 5 ^ fiveDepth) * spacingPower =
          5 ^ fiveDepth * ((left / 5 ^ fiveDepth) * spacingPower) := by ac_rfl
      have e2 : right * added + 5 ^ fiveDepth * (right / 5 ^ fiveDepth) * spacingPower =
          5 ^ fiveDepth * (right * (lift * lowerPower * unit) +
            (right / 5 ^ fiveDepth) * spacingPower) := by
        unfold added
        simp only [Nat.mul_add]
        congr 1
        · ac_rfl
        · ac_rfl
      rw [e1, e2] at hCancel
      exact hCancel
    have hDiv := sameRemainder_cancel_modulus (Nat.pow_pos (by decide)) hScaled
    -- reduce modulo five
    have hMod5 : SameRemainder 5 ((left / 5 ^ fiveDepth) * spacingPower)
        (right * (lift * lowerPower * unit) + (right / 5 ^ fiveDepth) * spacingPower) := hDiv
    -- replace powers by powers of four
    have hP : SameRemainder 5 spacingPower (4 ^ lift) := by
      unfold spacingPower
      rw [hPow2]
      exact spacing_power_mod_five hDepth lift
    have hLow : SameRemainder 5 lowerPower (4 ^ (lift - 1)) := spacing_power_mod_five hDepth (lift - 1)
    have hFour : 4 ^ lift = 4 ^ (lift - 1) * 4 := by
      rw [← Nat.pow_succ]
      congr 1
      omega
    have hLeftSide : SameRemainder 5 (4 ^ (lift - 1) * (4 * (left / 5 ^ fiveDepth)))
        ((left / 5 ^ fiveDepth) * spacingPower) := by
      have : SameRemainder 5 ((left / 5 ^ fiveDepth) * spacingPower)
          ((left / 5 ^ fiveDepth) * 4 ^ lift) :=
        SameRemainder.mul (SameRemainder.refl _ _) hP
      refine SameRemainder.symm (SameRemainder.trans this ?_)
      rw [hFour]
      unfold SameRemainder
      congr 1
      ac_rfl
    have hRightSide : SameRemainder 5
        (right * (lift * lowerPower * unit) + (right / 5 ^ fiveDepth) * spacingPower)
        (4 ^ (lift - 1) * (lift * (right * unit) + 4 * (right / 5 ^ fiveDepth))) := by
      have t1 : SameRemainder 5 (right * (lift * lowerPower * unit))
          (right * (lift * 4 ^ (lift - 1) * unit)) :=
        SameRemainder.mul (SameRemainder.refl _ _)
          (SameRemainder.mul (SameRemainder.mul (SameRemainder.refl _ _) hLow) (SameRemainder.refl _ _))
      have t2 : SameRemainder 5 ((right / 5 ^ fiveDepth) * spacingPower)
          ((right / 5 ^ fiveDepth) * (4 ^ (lift - 1) * 4)) := by
        refine SameRemainder.mul (SameRemainder.refl _ _) ?_
        rw [← hFour]
        exact hP
      refine SameRemainder.trans (SameRemainder.add t1 t2) ?_
      unfold SameRemainder
      congr 1
      simp only [Nat.mul_add]
      congr 1
      · ac_rfl
      · ac_rfl
    have hFinal : SameRemainder 5 (4 ^ (lift - 1) * (4 * (left / 5 ^ fiveDepth)))
        (4 ^ (lift - 1) * (lift * (right * unit) + 4 * (right / 5 ^ fiveDepth))) :=
      SameRemainder.trans hLeftSide (SameRemainder.trans hMod5 hRightSide)
    have hCop : Nat.Coprime 5 (4 ^ (lift - 1)) := (by decide : Nat.Coprime 5 4).pow_right _
    exact sameRemainder_cancel hCop hFinal
  · intro hCrit
    have hP : SameRemainder 5 spacingPower (4 ^ lift) := by
      unfold spacingPower
      rw [hPow2]
      exact spacing_power_mod_five hDepth lift
    have hLow : SameRemainder 5 lowerPower (4 ^ (lift - 1)) := spacing_power_mod_five hDepth (lift - 1)
    have hFour : 4 ^ lift = 4 ^ (lift - 1) * 4 := by
      rw [← Nat.pow_succ]
      congr 1
      omega
    have hLeftSide : SameRemainder 5 (4 ^ (lift - 1) * (4 * (left / 5 ^ fiveDepth)))
        ((left / 5 ^ fiveDepth) * spacingPower) := by
      have : SameRemainder 5 ((left / 5 ^ fiveDepth) * spacingPower)
          ((left / 5 ^ fiveDepth) * 4 ^ lift) :=
        SameRemainder.mul (SameRemainder.refl _ _) hP
      refine SameRemainder.symm (SameRemainder.trans this ?_)
      rw [hFour]
      unfold SameRemainder
      congr 1
      ac_rfl
    have hRightSide : SameRemainder 5
        (right * (lift * lowerPower * unit) + (right / 5 ^ fiveDepth) * spacingPower)
        (4 ^ (lift - 1) * (lift * (right * unit) + 4 * (right / 5 ^ fiveDepth))) := by
      have t1 : SameRemainder 5 (right * (lift * lowerPower * unit))
          (right * (lift * 4 ^ (lift - 1) * unit)) :=
        SameRemainder.mul (SameRemainder.refl _ _)
          (SameRemainder.mul (SameRemainder.mul (SameRemainder.refl _ _) hLow) (SameRemainder.refl _ _))
      have t2 : SameRemainder 5 ((right / 5 ^ fiveDepth) * spacingPower)
          ((right / 5 ^ fiveDepth) * (4 ^ (lift - 1) * 4)) := by
        refine SameRemainder.mul (SameRemainder.refl _ _) ?_
        rw [← hFour]
        exact hP
      refine SameRemainder.trans (SameRemainder.add t1 t2) ?_
      unfold SameRemainder
      congr 1
      simp only [Nat.mul_add]
      congr 1
      · ac_rfl
      · ac_rfl
    have hMul : SameRemainder 5 (4 ^ (lift - 1) * (4 * (left / 5 ^ fiveDepth)))
        (4 ^ (lift - 1) * (lift * (right * unit) + 4 * (right / 5 ^ fiveDepth))) :=
      SameRemainder.mul (SameRemainder.refl _ _) hCrit
    have hMod5 : SameRemainder 5 ((left / 5 ^ fiveDepth) * spacingPower)
        (right * (lift * lowerPower * unit) + (right / 5 ^ fiveDepth) * spacingPower) :=
      SameRemainder.trans (SameRemainder.symm hLeftSide)
        (SameRemainder.trans hMul (SameRemainder.symm hRightSide))
    have hScaled := sameRemainder_mul_modulus (factor := 5 ^ fiveDepth) hMod5
    have hCancel : SameRemainder (5 ^ (fiveDepth + 1))
        (5 ^ fiveDepth * (left / 5 ^ fiveDepth) * spacingPower)
        (right * added + 5 ^ fiveDepth * (right / 5 ^ fiveDepth) * spacingPower) := by
      rw [hBigFactor]
      have e1 : 5 ^ fiveDepth * ((left / 5 ^ fiveDepth) * spacingPower) =
          5 ^ fiveDepth * (left / 5 ^ fiveDepth) * spacingPower := by ac_rfl
      have e2 : 5 ^ fiveDepth * (right * (lift * lowerPower * unit) +
            (right / 5 ^ fiveDepth) * spacingPower) =
          right * added + 5 ^ fiveDepth * (right / 5 ^ fiveDepth) * spacingPower := by
        unfold added
        simp only [Nat.mul_add]
        congr 1
        · ac_rfl
        · ac_rfl
      rw [← e1, ← e2]
      exact hScaled
    have hAdded' := sameRemainder_add_left (amount := right * spacingPower) hCancel
    -- hAdded' : (5^d * qL * P + right * P) ~ (right * added + 5^d * qR * P + right * P)
    have hBalP' : right * spacingPower + 5 ^ fiveDepth * (left / 5 ^ fiveDepth) * spacingPower =
        left * spacingPower + 5 ^ fiveDepth * (right / 5 ^ fiveDepth) * spacingPower := hBalP.symm
    have hAdded : SameRemainder (5 ^ (fiveDepth + 1))
        (left * spacingPower + 5 ^ fiveDepth * (right / 5 ^ fiveDepth) * spacingPower)
        ((right * spacingPower + right * added) + 5 ^ fiveDepth * (right / 5 ^ fiveDepth) * spacingPower) := by
      have h1 : SameRemainder (5 ^ (fiveDepth + 1))
          (right * spacingPower + 5 ^ fiveDepth * (left / 5 ^ fiveDepth) * spacingPower)
          (right * spacingPower + (right * added + 5 ^ fiveDepth * (right / 5 ^ fiveDepth) * spacingPower)) := by
        simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hAdded'
      rw [hBalP'] at h1
      simpa [Nat.add_assoc] using h1
    have hComb : SameRemainder (5 ^ (fiveDepth + 1)) (left * spacingPower)
        (right * spacingPower + right * added) := by
      have h2 : SameRemainder (5 ^ (fiveDepth + 1))
          (5 ^ fiveDepth * (right / 5 ^ fiveDepth) * spacingPower + left * spacingPower)
          (5 ^ fiveDepth * (right / 5 ^ fiveDepth) * spacingPower + (right * spacingPower + right * added)) := by
        simpa [Nat.add_comm] using hAdded
      exact sameRemainder_cancel_add h2
    have hCand : SameRemainder (5 ^ (fiveDepth + 1)) (left * spacingPower)
        (right * 3 ^ (lift * ladderSpacing fiveDepth)) :=
      SameRemainder.trans hComb (SameRemainder.symm hRightFirst)
    exact hCand


/-- Criterion for the unlifted candidate (`lift = 0`), reduced modulo five. -/
theorem unlifted_candidate_criterion {fiveDepth : Nat}
    {left right : Nat}
    (hAgree : SameRemainder (5 ^ fiveDepth) left right) :
    SameRemainder (5 ^ (fiveDepth + 1)) left right ↔
      SameRemainder 5 (4 * (left / 5 ^ fiveDepth)) (4 * (right / 5 ^ fiveDepth)) := by
  have hBalance := sameRemainder_balance hAgree
  have hBigFactor : 5 ^ (fiveDepth + 1) = 5 ^ fiveDepth * 5 := Nat.pow_succ _ _
  constructor
  · intro hCand
    have hAdded : SameRemainder (5 ^ (fiveDepth + 1))
        (left + 5 ^ fiveDepth * (right / 5 ^ fiveDepth))
        (right + 5 ^ fiveDepth * (right / 5 ^ fiveDepth)) :=
      sameRemainder_add_left hCand
    rw [hBalance] at hAdded
    have hCancel : SameRemainder (5 ^ (fiveDepth + 1))
        (5 ^ fiveDepth * (left / 5 ^ fiveDepth)) (5 ^ fiveDepth * (right / 5 ^ fiveDepth)) :=
      sameRemainder_cancel_add hAdded
    have hDiv : SameRemainder 5 (left / 5 ^ fiveDepth) (right / 5 ^ fiveDepth) := by
      rw [hBigFactor] at hCancel
      exact sameRemainder_cancel_modulus (Nat.pow_pos (by decide)) hCancel
    exact SameRemainder.mul (SameRemainder.refl _ _) hDiv
  · intro hCrit
    have hCop : Nat.Coprime 5 4 := by decide
    have hDiv : SameRemainder 5 (left / 5 ^ fiveDepth) (right / 5 ^ fiveDepth) :=
      sameRemainder_cancel hCop hCrit
    have hScaled := sameRemainder_mul_modulus (factor := 5 ^ fiveDepth) hDiv
    have hCancel : SameRemainder (5 ^ (fiveDepth + 1))
        (5 ^ fiveDepth * (left / 5 ^ fiveDepth)) (5 ^ fiveDepth * (right / 5 ^ fiveDepth)) := by
      rw [hBigFactor]
      exact hScaled
    have hAdded := sameRemainder_add_left (amount := right) hCancel
    -- hAdded : (5^d * qL + right) ~ (5^d * qR + right)
    have h1 : SameRemainder (5 ^ (fiveDepth + 1))
        (left + 5 ^ fiveDepth * (right / 5 ^ fiveDepth))
        (right + 5 ^ fiveDepth * (right / 5 ^ fiveDepth)) := by
      unfold SameRemainder at hAdded ⊢
      rw [hBalance]
      rw [Nat.add_comm right (5 ^ fiveDepth * (left / 5 ^ fiveDepth)),
        Nat.add_comm right (5 ^ fiveDepth * (right / 5 ^ fiveDepth))]
      exact hAdded
    have h2 : SameRemainder (5 ^ (fiveDepth + 1))
        (5 ^ fiveDepth * (right / 5 ^ fiveDepth) + left)
        (5 ^ fiveDepth * (right / 5 ^ fiveDepth) + right) := by
      unfold SameRemainder at h1 ⊢
      rw [Nat.add_comm (5 ^ fiveDepth * (right / 5 ^ fiveDepth)) left,
        Nat.add_comm (5 ^ fiveDepth * (right / 5 ^ fiveDepth)) right]
      exact h1
    exact sameRemainder_cancel_add h2


/-- A linear congruence `target ≡ lift * coefficient + offset` modulo five has a solution
`lift < 5` when five does not divide the coefficient. -/
theorem exists_lift_mod_five {coefficient offset target : Nat} (hCoefficient : coefficient % 5 ≠ 0) :
    ∃ lift, lift < 5 ∧ SameRemainder 5 target (lift * coefficient + offset) := by
  have hc : coefficient % 5 = 1 ∨ coefficient % 5 = 2 ∨ coefficient % 5 = 3 ∨ coefficient % 5 = 4 := by
    omega
  have key : ∀ lift, (lift * coefficient + offset) % 5 =
      (lift * (coefficient % 5) + offset % 5) % 5 := by
    intro lift
    rw [Nat.add_mod, Nat.mul_mod, Nat.add_mod (lift * (coefficient % 5)) (offset % 5)]
    simp
  have ht : target % 5 < 5 := Nat.mod_lt _ (by decide)
  have ho : offset % 5 < 5 := Nat.mod_lt _ (by decide)
  unfold SameRemainder
  rcases hc with h | h | h | h
  · refine ⟨(target % 5 + 5 - offset % 5) % 5, by omega, ?_⟩
    rw [key, h]; omega
  · refine ⟨((target % 5 + 5 - offset % 5) * 3) % 5, by omega, ?_⟩
    rw [key, h]; omega
  · refine ⟨((target % 5 + 5 - offset % 5) * 2) % 5, by omega, ?_⟩
    rw [key, h]; omega
  · refine ⟨((target % 5 + 5 - offset % 5) * 4) % 5, by omega, ?_⟩
    rw [key, h]; omega


/-- If the two sides agree modulo `5^fiveDepth`, some lift by a multiple of the ladder spacing
makes them agree modulo `5^(fiveDepth+1)`. -/
theorem slopeSidesAgree_lift {fiveDepth greenCount redLength : Nat} (hDepth : fiveDepth ≥ 1)
    (hAgree : SlopeSidesAgree fiveDepth greenCount redLength) :
    ∃ lift, lift < 5 ∧
      SlopeSidesAgree (fiveDepth + 1) greenCount (redLength + lift * ladderSpacing fiveDepth) := by
  obtain ⟨unit, hStep, hUnit⟩ := spacing_step_difference hDepth
  let left := slopeLeftSide greenCount redLength
  let right := slopeRightSide greenCount redLength
  have hRightNot : ¬ 5 ∣ right := by
    unfold right slopeRightSide
    intro h
    have hCop : Nat.Coprime 5 (3 ^ (greenCount + redLength)) := (by decide : Nat.Coprime 5 3).pow_right _
    have : 5 ∣ 1 := by
      have hg := Nat.dvd_gcd (Nat.dvd_refl 5) h
      rw [Nat.coprime_iff_gcd_eq_one.mp hCop] at hg
      exact hg
    omega
  have hCoeff : (right * unit) % 5 ≠ 0 := by
    intro hZero
    have hDvd : 5 ∣ right * unit := Nat.dvd_of_mod_eq_zero hZero
    have hCop := coprime_five_of_not_dvd hRightNot
    exact hUnit (Nat.Coprime.dvd_of_dvd_mul_left hCop hDvd)
  obtain ⟨lift, hLiftLt, hLift⟩ := exists_lift_mod_five (coefficient := right * unit)
    (offset := 4 * (right / 5 ^ fiveDepth)) (target := 4 * (left / 5 ^ fiveDepth)) hCoeff
  refine ⟨lift, hLiftLt, ?_⟩
  unfold SlopeSidesAgree
  rw [slopeLeftSide_add, slopeRightSide_add]
  change SameRemainder (5 ^ (fiveDepth + 1))
    (left * 2 ^ (lift * ladderSpacing fiveDepth))
    (right * 3 ^ (lift * ladderSpacing fiveDepth))
  by_cases hZero : lift = 0
  · subst hZero
    simp only [Nat.zero_mul, Nat.pow_zero, Nat.mul_one]
    apply (unlifted_candidate_criterion hAgree).mpr
    simpa using hLift
  · have hPos : lift ≥ 1 := by omega
    exact (lifted_candidate_criterion hDepth hAgree hStep hPos).mpr hLift

/-- Every five-depth at least one has a red length whose two sides agree, when the green count is even. -/
theorem slopeSidesAgree_exists_of_even {greenCount : Nat} (hEven : greenCount % 2 = 0) :
    ∀ fiveDepth, fiveDepth ≥ 1 → ∃ redLength, SlopeSidesAgree fiveDepth greenCount redLength := by
  intro fiveDepth
  induction fiveDepth with
  | zero => intro h; omega
  | succ fiveDepth ih =>
    intro _
    by_cases hZero : fiveDepth = 0
    · subst hZero
      exact slopeSidesAgree_one_exists_of_even hEven
    · have hPrev : fiveDepth ≥ 1 := by omega
      obtain ⟨redLength, hAgree⟩ := ih hPrev
      obtain ⟨lift, _, hLift⟩ := slopeSidesAgree_lift hPrev hAgree
      exact ⟨_, hLift⟩


/-! ## Main ladder statements -/

/-- Adding a multiple of the ladder spacing preserves agreement in both directions. -/
theorem slopeSidesAgree_add_multiple_iff {fiveDepth greenCount redLength multiple : Nat}
    (hDepth : fiveDepth ≥ 1) :
    SlopeSidesAgree fiveDepth greenCount (redLength + ladderSpacing fiveDepth * multiple) ↔
      SlopeSidesAgree fiveDepth greenCount redLength := by
  have hStep : SameRemainder (5 ^ fiveDepth) (2 ^ (ladderSpacing fiveDepth * multiple))
      (3 ^ (ladderSpacing fiveDepth * multiple)) :=
    (two_pow_agree_three_pow_iff hDepth).mpr ⟨multiple, rfl⟩
  constructor
  · intro hSum
    unfold SlopeSidesAgree at *
    rw [slopeLeftSide_add, slopeRightSide_add] at hSum
    -- left * 2^extra ≡ right * 3^extra ≡ right * 2^extra
    have hRight : SameRemainder (5 ^ fiveDepth)
        (slopeRightSide greenCount redLength * 3 ^ (ladderSpacing fiveDepth * multiple))
        (slopeRightSide greenCount redLength * 2 ^ (ladderSpacing fiveDepth * multiple)) :=
      SameRemainder.mul (SameRemainder.refl _ _) (SameRemainder.symm hStep)
    have hMid := SameRemainder.trans hSum hRight
    have hCop : Nat.Coprime (5 ^ fiveDepth) (2 ^ (ladderSpacing fiveDepth * multiple)) :=
      (five_pow_coprime_two fiveDepth).pow_right _
    have hMid' : SameRemainder (5 ^ fiveDepth)
        (2 ^ (ladderSpacing fiveDepth * multiple) * slopeLeftSide greenCount redLength)
        (2 ^ (ladderSpacing fiveDepth * multiple) * slopeRightSide greenCount redLength) := by
      unfold SameRemainder at hMid ⊢
      rw [Nat.mul_comm (2 ^ (ladderSpacing fiveDepth * multiple)) (slopeLeftSide greenCount redLength),
        Nat.mul_comm (2 ^ (ladderSpacing fiveDepth * multiple)) (slopeRightSide greenCount redLength)]
      exact hMid
    exact sameRemainder_cancel hCop hMid'
  · intro hBase
    exact slopeSidesAgree_add_multiple hDepth hBase

/-- Even green count: for every five-depth `k ≥ 1`, the red lengths whose two slope sides
agree modulo `5^k` are exactly one residue family modulo the ladder spacing `2 * 5^(k-1)`. -/
theorem powers_of_five_ladder_even_green {greenCount fiveDepth : Nat}
    (hEven : greenCount % 2 = 0) (hDepth : fiveDepth ≥ 1) :
    ∃ residue, residue < ladderSpacing fiveDepth ∧
      ∀ redLength, SlopeSidesAgree fiveDepth greenCount redLength ↔
        redLength % ladderSpacing fiveDepth = residue := by
  obtain ⟨witness, hWitness⟩ := slopeSidesAgree_exists_of_even hEven fiveDepth hDepth
  have hSpacingPos : ladderSpacing fiveDepth ≥ 1 := by
    unfold ladderSpacing
    have : 0 < 5 ^ (fiveDepth - 1) := Nat.pow_pos (by decide)
    omega
  refine ⟨witness % ladderSpacing fiveDepth, Nat.mod_lt _ (by omega), ?_⟩
  intro redLength
  constructor
  · intro h
    exact slopeSidesAgree_difference hDepth h hWitness
  · intro hMod
    rcases Nat.le_total witness redLength with hLe | hLe
    · have hZero : (redLength - witness) % ladderSpacing fiveDepth = 0 :=
        Nat.sub_mod_eq_zero_of_mod_eq hMod
      obtain ⟨multiple, hMultiple⟩ := Nat.dvd_of_mod_eq_zero hZero
      have hRed : redLength = witness + ladderSpacing fiveDepth * multiple := by omega
      rw [hRed]
      exact slopeSidesAgree_add_multiple hDepth hWitness
    · have hZero : (witness - redLength) % ladderSpacing fiveDepth = 0 :=
        Nat.sub_mod_eq_zero_of_mod_eq (Eq.symm hMod)
      obtain ⟨multiple, hMultiple⟩ := Nat.dvd_of_mod_eq_zero hZero
      have hWit : witness = redLength + ladderSpacing fiveDepth * multiple := by omega
      rw [hWit] at hWitness
      exact (slopeSidesAgree_add_multiple_iff hDepth).mp hWitness

/-- Odd green count: at every five-depth `k ≥ 1`, no red length makes the two slope sides
agree modulo `5^k`. -/
theorem powers_of_five_ladder_odd_green {greenCount fiveDepth redLength : Nat}
    (hOdd : greenCount % 2 = 1) (hDepth : fiveDepth ≥ 1) :
    ¬ SlopeSidesAgree fiveDepth greenCount redLength := by
  intro h
  exact slopeSidesAgree_one_none_of_odd hOdd (slopeSidesAgree_of_le hDepth h)

/-- The green count eight case: the red lengths with `5^k` dividing the slope sides' difference,
stated as agreement of the two sides, form exactly one residue family modulo `2 * 5^(k-1)`. -/
theorem powers_of_five_ladder_green_eight {fiveDepth : Nat} (hDepth : fiveDepth ≥ 1) :
    ∃ residue, residue < ladderSpacing fiveDepth ∧
      ∀ redLength, SlopeSidesAgree fiveDepth 8 redLength ↔
        redLength % ladderSpacing fiveDepth = residue :=
  powers_of_five_ladder_even_green (by decide) hDepth

/-- Each extra factor of five keeps one fifth of the surviving red lengths:
the spacing at depth `k+1` is five times the spacing at depth `k`. -/
theorem ladderSpacing_succ {fiveDepth : Nat} (hDepth : fiveDepth ≥ 1) :
    ladderSpacing (fiveDepth + 1) = 5 * ladderSpacing fiveDepth := by
  unfold ladderSpacing
  rw [show fiveDepth + 1 - 1 = (fiveDepth - 1) + 1 by omega, Nat.pow_succ]
  ac_rfl

#print axioms nine_four_difference_dvd_iff
#print axioms powers_of_five_ladder_even_green
#print axioms powers_of_five_ladder_odd_green
#print axioms powers_of_five_ladder_green_eight

end LeanStructural
