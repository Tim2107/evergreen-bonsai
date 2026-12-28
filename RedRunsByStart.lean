import Branching
import Rulers
import Spacing
import Vines

/-!
# Red Runs by Start: Three-Way Odd Partition and the Maximal Short-Shoot Segment Bijection

Pure `Nat` formalization of `red-runs-by-start-proof.md`
(sub-site `https://collatz.cumulus-chess.com/plus/#redruns`), in Goldie's botanical naming:
- **Part A**: every positive odd number is exactly one of a short shoot (`3 mod 4`, red),
  a long shoot (`1 mod 8`, green), or a blue seed (`5 mod 8`).
- **Part B**: every short shoot lies in exactly one finite maximal red segment, whose start is
  `redRunStart runLength coprimeFactor = 4 * 3 ^ (runLength - 1) * coprimeFactor - 1`.
  The forward short-shoot step is `node ↦ (2 * node - 1) / 3`; the upward parent is
  `(3 * node + 1) / 2`.
- **Part C**: incoming handoff (seed or long shoot) and outgoing handoff (vine or long shoot).

The node at 0-based `stepIndex` of the segment is
`redRunNode runLength stepIndex coprimeFactor
  = 2 ^ (stepIndex + 2) * 3 ^ (runLength - 1 - stepIndex) * coprimeFactor - 1`.
-/

namespace LeanStructural

/-! ## Part A: Complete Three-Way Partition of Positive Odd Numbers (mod 8) -/

/-- Short shoot (red node): odd number congruent to 3 mod 4. -/
def isShortShoot (node : Nat) : Prop :=
  node % 4 = 3

/-- Long shoot (green node): odd number congruent to 1 mod 8. -/
def isLongShoot (node : Nat) : Prop :=
  node % 8 = 1

/-- A factor coprime to 6: positive, odd, and not divisible by 3. -/
def coprimeToSix (coprimeFactor : Nat) : Prop :=
  coprimeFactor > 0 ∧ coprimeFactor % 2 = 1 ∧ coprimeFactor % 3 ≠ 0

theorem isShortShoot_iff_isRedNode (node : Nat) : isShortShoot node ↔ isRedNode node := Iff.rfl

theorem isLongShoot_iff_isGreenNode (node : Nat) : isLongShoot node ↔ isGreenNode node := Iff.rfl

/-- Exhaustiveness: every odd natural number is a short shoot, a long shoot, or a seed. -/
theorem odd_shortShoot_or_longShoot_or_seed {node : Nat} (hOdd : isOdd node) :
    isShortShoot node ∨ isLongShoot node ∨ isSeed node := by
  unfold isOdd at hOdd
  unfold isShortShoot isLongShoot isSeed
  omega

/-- No short shoot is a long shoot. -/
theorem shortShoot_not_longShoot {node : Nat} (hShort : isShortShoot node) :
    ¬ isLongShoot node := by
  unfold isShortShoot at hShort
  unfold isLongShoot
  omega

/-- No short shoot is a seed. -/
theorem shortShoot_not_seed {node : Nat} (hShort : isShortShoot node) :
    ¬ isSeed node := by
  unfold isShortShoot at hShort
  unfold isSeed
  omega

/-- No long shoot is a seed. -/
theorem longShoot_not_seed {node : Nat} (hLong : isLongShoot node) :
    ¬ isSeed node := by
  unfold isLongShoot at hLong
  unfold isSeed
  omega

/-- Pairwise disjointness: no natural number belongs to two of the three classes. -/
theorem shortShoot_longShoot_seed_pairwise_disjoint (node : Nat) :
    ¬ (isShortShoot node ∧ isLongShoot node) ∧
    ¬ (isShortShoot node ∧ isSeed node) ∧
    ¬ (isLongShoot node ∧ isSeed node) := by
  unfold isShortShoot isLongShoot isSeed
  omega

/-- The three classes are exactly the odd numbers, each in exactly one class. -/
theorem odd_three_way_partition (node : Nat) :
    isOdd node ↔
      (isShortShoot node ∨ isLongShoot node ∨ isSeed node) := by
  unfold isOdd isShortShoot isLongShoot isSeed
  omega

/-- A factor coprime to 6 is exactly a positive number congruent to 1 or 5 mod 6. -/
theorem coprimeToSix_iff_mod_six (coprimeFactor : Nat) :
    coprimeToSix coprimeFactor ↔
      coprimeFactor > 0 ∧ (coprimeFactor % 6 = 1 ∨ coprimeFactor % 6 = 5) := by
  unfold coprimeToSix
  omega

/-! ## Valuation helpers for the unique factorization `value = 2 ^ twoExponent * 3 ^ threeExponent * coprimeFactor` -/

/-- `twoAdicVal` is unchanged by multiplying with an odd number. -/
theorem twoAdicVal_odd_mul {oddFactor : Nat} (hOdd : oddFactor % 2 = 1) (value : Nat) :
    twoAdicVal (oddFactor * value) = twoAdicVal value := by
  cases value with
  | zero => rw [Nat.mul_zero]
  | succ k =>
    by_cases hEven : (k + 1) % 2 = 0
    · have hHalfPos : (k + 1) / 2 > 0 := by omega
      have hSelf : k + 1 = 2 * ((k + 1) / 2) := by omega
      have hMul : oddFactor * (k + 1) = 2 * (oddFactor * ((k + 1) / 2)) := by
        calc oddFactor * (k + 1) = oddFactor * (2 * ((k + 1) / 2)) := by rw [← hSelf]
          _ = 2 * (oddFactor * ((k + 1) / 2)) := by ac_rfl
      have hRhs : twoAdicVal (k + 1) = twoAdicVal ((k + 1) / 2) + 1 :=
        calc twoAdicVal (k + 1)
          _ = twoAdicVal (2 * ((k + 1) / 2)) := by rw [← hSelf]
          _ = twoAdicVal ((k + 1) / 2) + 1 := twoAdicVal_two_mul hHalfPos
      have hProdPos : oddFactor * ((k + 1) / 2) > 0 := Nat.mul_pos (by omega) hHalfPos
      rw [hMul, twoAdicVal_two_mul hProdPos, hRhs]
      rw [twoAdicVal_odd_mul hOdd ((k + 1) / 2)]
    · have hOddValue : (k + 1) % 2 = 1 := by omega
      have hOddProd : (oddFactor * (k + 1)) % 2 = 1 := by
        rw [Nat.mul_mod, hOdd, hOddValue]
      rw [twoAdicVal_odd hOddProd, twoAdicVal_odd hOddValue]
termination_by value

theorem twoAdicVal_pow_two_mul (exponent : Nat) {value : Nat} (hPos : value > 0) :
    twoAdicVal (2 ^ exponent * value) = exponent + twoAdicVal value := by
  induction exponent with
  | zero => simp
  | succ exponent ih =>
    have hEq : 2 ^ (exponent + 1) * value = 2 * (2 ^ exponent * value) := by
      rw [Nat.pow_succ]
      ac_rfl
    have hMulPos : 2 ^ exponent * value > 0 :=
      Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) hPos
    rw [hEq, twoAdicVal_two_mul hMulPos, ih]
    omega

/-- Every positive number is `2 ^ twoAdicVal` times an odd part. -/
theorem twoAdicVal_split {value : Nat} (hPos : value > 0) :
    value = 2 ^ twoAdicVal value * (value / 2 ^ twoAdicVal value) ∧
      (value / 2 ^ twoAdicVal value) % 2 = 1 := by
  have hDvd : 2 ^ twoAdicVal value ∣ value :=
    pow_two_dvd_of_twoAdicVal_ge _ _ hPos (Nat.le_refl _)
  have hEq : value = 2 ^ twoAdicVal value * (value / 2 ^ twoAdicVal value) :=
    (Nat.mul_div_cancel' hDvd).symm
  refine ⟨hEq, ?_⟩
  have hQuotPos : value / 2 ^ twoAdicVal value > 0 := by
    rcases Nat.eq_zero_or_pos (value / 2 ^ twoAdicVal value) with h0 | h
    · rw [h0, Nat.mul_zero] at hEq; omega
    · exact h
  by_cases hOdd : (value / 2 ^ twoAdicVal value) % 2 = 1
  · exact hOdd
  · exfalso
    have hEven : (value / 2 ^ twoAdicVal value) % 2 = 0 := by omega
    have hHalf : value / 2 ^ twoAdicVal value = 2 * ((value / 2 ^ twoAdicVal value) / 2) := by
      omega
    have hNext : 2 ^ (twoAdicVal value + 1) ∣ value := by
      refine ⟨(value / 2 ^ twoAdicVal value) / 2, ?_⟩
      calc value = 2 ^ twoAdicVal value * (value / 2 ^ twoAdicVal value) := hEq
        _ = 2 ^ twoAdicVal value * (2 * ((value / 2 ^ twoAdicVal value) / 2)) := by rw [← hHalf]
        _ = 2 ^ (twoAdicVal value + 1) * ((value / 2 ^ twoAdicVal value) / 2) := by
          rw [Nat.pow_succ]; ac_rfl
    have _ := hQuotPos
    have _ := hNext
    -- a higher power would raise the valuation
    have hVal : twoAdicVal value = twoAdicVal value + 1 + twoAdicVal ((value / 2 ^ twoAdicVal value) / 2) := by
      calc twoAdicVal value
        _ = twoAdicVal (2 ^ (twoAdicVal value + 1) * ((value / 2 ^ twoAdicVal value) / 2)) := by
          congr 1
          calc value = 2 ^ twoAdicVal value * (value / 2 ^ twoAdicVal value) := hEq
            _ = 2 ^ twoAdicVal value * (2 * ((value / 2 ^ twoAdicVal value) / 2)) := by rw [← hHalf]
            _ = 2 ^ (twoAdicVal value + 1) * ((value / 2 ^ twoAdicVal value) / 2) := by
              rw [Nat.pow_succ]; ac_rfl
        _ = twoAdicVal value + 1 + twoAdicVal ((value / 2 ^ twoAdicVal value) / 2) :=
          twoAdicVal_pow_two_mul _ (by omega)
    omega

/-- Every positive number is `3 ^ threeAdicVal` times a part not divisible by 3. -/
theorem threeAdicVal_split {value : Nat} (hPos : value > 0) :
    value = 3 ^ threeAdicVal value * (value / 3 ^ threeAdicVal value) ∧
      (value / 3 ^ threeAdicVal value) % 3 ≠ 0 := by
  have hDvd : 3 ^ threeAdicVal value ∣ value :=
    pow_three_dvd_of_threeAdicVal_ge _ _ hPos (Nat.le_refl _)
  have hEq : value = 3 ^ threeAdicVal value * (value / 3 ^ threeAdicVal value) :=
    (Nat.mul_div_cancel' hDvd).symm
  refine ⟨hEq, ?_⟩
  by_cases hNot : (value / 3 ^ threeAdicVal value) % 3 ≠ 0
  · exact hNot
  · exfalso
    have hDiv : (value / 3 ^ threeAdicVal value) % 3 = 0 := by omega
    have hThird : value / 3 ^ threeAdicVal value = 3 * ((value / 3 ^ threeAdicVal value) / 3) := by
      omega
    have hQuotPos : value / 3 ^ threeAdicVal value > 0 := by
      rcases Nat.eq_zero_or_pos (value / 3 ^ threeAdicVal value) with h0 | h
      · rw [h0, Nat.mul_zero] at hEq; omega
      · exact h
    have hRestPos : (value / 3 ^ threeAdicVal value) / 3 > 0 := by omega
    have hRewrite : value = 3 ^ (threeAdicVal value + 1) * ((value / 3 ^ threeAdicVal value) / 3) := by
      calc value = 3 ^ threeAdicVal value * (value / 3 ^ threeAdicVal value) := hEq
        _ = 3 ^ threeAdicVal value * (3 * ((value / 3 ^ threeAdicVal value) / 3)) := by rw [← hThird]
        _ = 3 ^ (threeAdicVal value + 1) * ((value / 3 ^ threeAdicVal value) / 3) := by
          rw [Nat.pow_succ]; ac_rfl
    have hVal : threeAdicVal value =
        threeAdicVal value + 1 + threeAdicVal ((value / 3 ^ threeAdicVal value) / 3) := by
      calc threeAdicVal value
        _ = threeAdicVal (3 ^ (threeAdicVal value + 1) * ((value / 3 ^ threeAdicVal value) / 3)) := by
          rw [← hRewrite]
        _ = threeAdicVal value + 1 + threeAdicVal ((value / 3 ^ threeAdicVal value) / 3) :=
          threeAdicVal_pow_three_mul _ hRestPos
    omega

/-- The exponent of 2 in a product `2 ^ exponent * oddPart` with `oddPart` odd is `exponent`. -/
theorem twoAdicVal_pow_two_mul_odd (exponent : Nat) {oddPart : Nat} (hOdd : oddPart % 2 = 1) :
    twoAdicVal (2 ^ exponent * oddPart) = exponent := by
  rw [twoAdicVal_pow_two_mul exponent (by omega), twoAdicVal_odd hOdd]
  omega

/-- The exponent of 3 in a product `3 ^ exponent * rest` with `rest` not divisible by 3 is `exponent`. -/
theorem threeAdicVal_pow_three_mul_coprime (exponent : Nat) {rest : Nat}
    (hRest : rest % 3 ≠ 0) (hPos : rest > 0) :
    threeAdicVal (3 ^ exponent * rest) = exponent := by
  rw [threeAdicVal_pow_three_mul exponent hPos, threeAdicVal_not_dvd hRest]
  omega

/-! ## Part B: Red Runs by Start -/

/-- Node at 0-based `stepIndex` of the maximal red segment of length `runLength`
with factor `coprimeFactor`. -/
def redRunNode (runLength stepIndex coprimeFactor : Nat) : Nat :=
  2 ^ (stepIndex + 2) * 3 ^ (runLength - 1 - stepIndex) * coprimeFactor - 1

/-- Start of the maximal red segment: `4 * 3 ^ (runLength - 1) * coprimeFactor - 1`. -/
def redRunStart (runLength coprimeFactor : Nat) : Nat :=
  4 * 3 ^ (runLength - 1) * coprimeFactor - 1

/-- Start written with 0-indexed `extraSteps`, where `runLength = extraSteps + 1`. -/
def redRunStartByExtraSteps (extraSteps coprimeFactor : Nat) : Nat :=
  4 * 3 ^ extraSteps * coprimeFactor - 1

theorem redRunStart_eq_redRunStartByExtraSteps (extraSteps coprimeFactor : Nat) :
    redRunStart (extraSteps + 1) coprimeFactor = redRunStartByExtraSteps extraSteps coprimeFactor := by
  unfold redRunStart redRunStartByExtraSteps
  rw [Nat.add_sub_cancel]

theorem redRunStart_eq_redRunNode_zero (runLength coprimeFactor : Nat) :
    redRunStart runLength coprimeFactor = redRunNode runLength 0 coprimeFactor := by
  unfold redRunStart redRunNode
  rw [Nat.sub_zero, Nat.zero_add]

/-- The product behind a red node is at least 4 when the factor is positive. -/
theorem redRunNode_product_ge_four {runLength stepIndex coprimeFactor : Nat}
    (hFactor : coprimeFactor > 0) :
    2 ^ (stepIndex + 2) * 3 ^ (runLength - 1 - stepIndex) * coprimeFactor ≥ 4 := by
  have hTwo : 2 ^ (stepIndex + 2) ≥ 4 := by
    have : 2 ^ (stepIndex + 2) = 4 * 2 ^ stepIndex := by
      rw [Nat.pow_add]
      show 2 ^ stepIndex * 4 = 4 * 2 ^ stepIndex
      ac_rfl
    have hPow : 2 ^ stepIndex ≥ 1 := Nat.pow_pos (by decide : 0 < 2)
    omega
  have hThree : 3 ^ (runLength - 1 - stepIndex) ≥ 1 := Nat.pow_pos (by decide : 0 < 3)
  have h1 : 2 ^ (stepIndex + 2) * 3 ^ (runLength - 1 - stepIndex) ≥ 4 * 1 :=
    Nat.mul_le_mul hTwo hThree
  have h2 : 2 ^ (stepIndex + 2) * 3 ^ (runLength - 1 - stepIndex) * coprimeFactor ≥ 4 * 1 :=
    Nat.mul_le_mul h1 hFactor
  omega

theorem redRunNode_add_one {runLength stepIndex coprimeFactor : Nat}
    (hFactor : coprimeFactor > 0) :
    redRunNode runLength stepIndex coprimeFactor + 1 =
      2 ^ (stepIndex + 2) * 3 ^ (runLength - 1 - stepIndex) * coprimeFactor := by
  unfold redRunNode
  have := redRunNode_product_ge_four (runLength := runLength) (stepIndex := stepIndex) hFactor
  omega

/-- Exact red-step transition, multiplicative form:
`3 * next + 1 = 2 * current` for consecutive nodes of a red segment. -/
theorem redRunNode_step_transition {runLength stepIndex coprimeFactor : Nat}
    (hFactor : coprimeFactor > 0) (hStep : stepIndex + 1 < runLength) :
    3 * redRunNode runLength (stepIndex + 1) coprimeFactor + 1 =
      2 * redRunNode runLength stepIndex coprimeFactor := by
  have hNext := redRunNode_add_one (runLength := runLength) (stepIndex := stepIndex + 1) hFactor
  have hCur := redRunNode_add_one (runLength := runLength) (stepIndex := stepIndex) hFactor
  have hExpThree : runLength - 1 - stepIndex = (runLength - 1 - (stepIndex + 1)) + 1 := by omega
  have hProd :
      3 * (2 ^ (stepIndex + 1 + 2) * 3 ^ (runLength - 1 - (stepIndex + 1)) * coprimeFactor) =
        2 * (2 ^ (stepIndex + 2) * 3 ^ (runLength - 1 - stepIndex) * coprimeFactor) := by
    have hPowTwo : 2 ^ (stepIndex + 1 + 2) = 2 ^ (stepIndex + 2) * 2 :=
      Nat.pow_succ 2 (stepIndex + 2)
    have hPowThree : 3 ^ (runLength - 1 - stepIndex) =
        3 ^ (runLength - 1 - (stepIndex + 1)) * 3 := by
      rw [hExpThree]; exact Nat.pow_succ 3 _
    rw [hPowTwo, hPowThree]
    ac_rfl
  omega

/-- Exact red-step transition, division form: the next node is `(2 * current - 1) / 3`. -/
theorem redRunNode_step_eq_shortShootRaw {runLength stepIndex coprimeFactor : Nat}
    (hFactor : coprimeFactor > 0) (hStep : stepIndex + 1 < runLength) :
    redRunNode runLength (stepIndex + 1) coprimeFactor =
      shortShootRaw (redRunNode runLength stepIndex coprimeFactor) := by
  have hTrans := redRunNode_step_transition hFactor hStep
  unfold shortShootRaw
  omega

/-- Every node of a red segment is a short shoot (`3 mod 4`). -/
theorem redRunNode_isShortShoot {runLength stepIndex coprimeFactor : Nat}
    (_hFactorOdd : coprimeFactor % 2 = 1) (hFactor : coprimeFactor > 0) :
    isShortShoot (redRunNode runLength stepIndex coprimeFactor) := by
  have hAdd := redRunNode_add_one (runLength := runLength) (stepIndex := stepIndex) hFactor
  unfold isShortShoot
  have hFour : 2 ^ (stepIndex + 2) * 3 ^ (runLength - 1 - stepIndex) * coprimeFactor =
      4 * (2 ^ stepIndex * 3 ^ (runLength - 1 - stepIndex) * coprimeFactor) := by
    have : 2 ^ (stepIndex + 2) = 4 * 2 ^ stepIndex := by
      rw [Nat.pow_add]
      show 2 ^ stepIndex * 4 = 4 * 2 ^ stepIndex
      ac_rfl
    rw [this]; ac_rfl
  omega

/-- Start minimality: `(start + 1) % 8 = 4`, hence `start % 8 = 3`. -/
theorem redRunStart_add_one_mod_eight {runLength coprimeFactor : Nat}
    (hLength : runLength ≥ 1) (hCoprime : coprimeToSix coprimeFactor) :
    (redRunStart runLength coprimeFactor + 1) % 8 = 4 := by
  obtain ⟨hPos, hOdd, _⟩ := hCoprime
  have hAdd := redRunNode_add_one (runLength := runLength) (stepIndex := 0) hPos
  rw [← redRunStart_eq_redRunNode_zero] at hAdd
  rw [hAdd]
  have hOddPow : (3 ^ (runLength - 1 - 0) * coprimeFactor) % 2 = 1 := by
    rw [Nat.mul_mod, pow_three_odd, hOdd]
  have hEq : 2 ^ (0 + 2) * 3 ^ (runLength - 1 - 0) * coprimeFactor =
      4 * (3 ^ (runLength - 1 - 0) * coprimeFactor) := by
    rw [show (0 + 2) = 2 from rfl]; ac_rfl
  rw [hEq]
  have _ := hLength
  omega

theorem redRunStart_mod_eight {runLength coprimeFactor : Nat}
    (hLength : runLength ≥ 1) (hCoprime : coprimeToSix coprimeFactor) :
    redRunStart runLength coprimeFactor % 8 = 3 := by
  have := redRunStart_add_one_mod_eight hLength hCoprime
  omega

/-- No prior red step: the upward parent `(3 * start + 1) / 2` of a red-segment start
is not a short shoot, so no short shoot steps forward into the start. -/
theorem redRunStart_no_prior_red_step {runLength coprimeFactor : Nat}
    (hLength : runLength ≥ 1) (hCoprime : coprimeToSix coprimeFactor) :
    ¬ isShortShoot (shortShootParentRaw (redRunStart runLength coprimeFactor)) := by
  have hMod := redRunStart_mod_eight hLength hCoprime
  unfold shortShootParentRaw isShortShoot
  omega

/-- The parent of a red-segment start is odd and not a short shoot: a long shoot or a seed. -/
theorem redRunStart_parent_longShoot_or_seed {runLength coprimeFactor : Nat}
    (hLength : runLength ≥ 1) (hCoprime : coprimeToSix coprimeFactor) :
    isLongShoot (shortShootParentRaw (redRunStart runLength coprimeFactor)) ∨
      isSeed (shortShootParentRaw (redRunStart runLength coprimeFactor)) := by
  have hMod := redRunStart_mod_eight hLength hCoprime
  unfold shortShootParentRaw isLongShoot isSeed
  omega

/-- End of the segment: `end + 1 = 2 ^ (runLength + 1) * coprimeFactor`. -/
theorem redRunEnd_add_one {runLength coprimeFactor : Nat}
    (hLength : runLength ≥ 1) (hFactor : coprimeFactor > 0) :
    redRunNode runLength (runLength - 1) coprimeFactor + 1 =
      2 ^ (runLength + 1) * coprimeFactor := by
  rw [redRunNode_add_one hFactor]
  have hThree : runLength - 1 - (runLength - 1) = 0 := by omega
  have hTwo : runLength - 1 + 2 = runLength + 1 := by omega
  rw [hThree, hTwo, Nat.pow_zero, Nat.mul_one]

/-- End maximality: `end + 1` is not divisible by 3, so no further short-shoot step
is possible and the segment has exact finite length `runLength`. -/
theorem redRunEnd_no_further_red_step {runLength coprimeFactor : Nat}
    (hLength : runLength ≥ 1) (hCoprime : coprimeToSix coprimeFactor) :
    (redRunNode runLength (runLength - 1) coprimeFactor + 1) % 3 ≠ 0 ∧
      shortShoot (redRunNode runLength (runLength - 1) coprimeFactor) = none := by
  obtain ⟨hPos, hOdd, hNotThree⟩ := hCoprime
  have hEnd := redRunEnd_add_one hLength hPos
  have hNotDvd : (redRunNode runLength (runLength - 1) coprimeFactor + 1) % 3 ≠ 0 := by
    rw [hEnd, Nat.mul_mod]
    have hTwo := pow_two_not_dvd_three (runLength + 1)
    have hTwoMod : 2 ^ (runLength + 1) % 3 = 1 ∨ 2 ^ (runLength + 1) % 3 = 2 := by omega
    have hFacMod : coprimeFactor % 3 = 1 ∨ coprimeFactor % 3 = 2 := by omega
    rcases hTwoMod with h | h <;> rcases hFacMod with g | g <;> rw [h, g] <;> decide
  refine ⟨hNotDvd, ?_⟩
  unfold shortShoot
  have hCond : ¬ ((redRunNode runLength (runLength - 1) coprimeFactor) % 2 = 1 ∧
      (redRunNode runLength (runLength - 1) coprimeFactor) % 3 = 2) := by
    omega
  simp [hCond]

/-- Interior nodes (before the end) do admit the next short-shoot step. -/
theorem redRunNode_interior_shortShoot_step {runLength stepIndex coprimeFactor : Nat}
    (hFactor : coprimeFactor > 0) (hFactorOdd : coprimeFactor % 2 = 1)
    (hStep : stepIndex + 1 < runLength) :
    shortShoot (redRunNode runLength stepIndex coprimeFactor) =
      some (redRunNode runLength (stepIndex + 1) coprimeFactor) := by
  have hNext := redRunNode_step_eq_shortShootRaw hFactor hStep
  have hAdd := redRunNode_add_one (runLength := runLength) (stepIndex := stepIndex) hFactor
  have hThreeDvd : (redRunNode runLength stepIndex coprimeFactor + 1) % 3 = 0 := by
    rw [hAdd]
    have hExp : runLength - 1 - stepIndex = (runLength - 1 - stepIndex - 1) + 1 := by omega
    have hPowThree : 3 ^ (runLength - 1 - stepIndex) =
        3 ^ (runLength - 1 - stepIndex - 1) * 3 := by
      rw [hExp]; exact Nat.pow_succ 3 _
    rw [hPowThree]
    have : 2 ^ (stepIndex + 2) * (3 ^ (runLength - 1 - stepIndex - 1) * 3) * coprimeFactor =
        3 * (2 ^ (stepIndex + 2) * 3 ^ (runLength - 1 - stepIndex - 1) * coprimeFactor) := by
      ac_rfl
    rw [this]
    omega
  have hShort := redRunNode_isShortShoot (runLength := runLength) (stepIndex := stepIndex) hFactorOdd hFactor
  unfold isShortShoot at hShort
  unfold shortShoot
  have hCond : (redRunNode runLength stepIndex coprimeFactor) % 2 = 1 ∧
      (redRunNode runLength stepIndex coprimeFactor) % 3 = 2 := by omega
  simp [hCond, ← hNext]

/-! ### Existence and uniqueness -/

/-- The run length recovered from a short shoot `node`. -/
def redRunLengthOf (node : Nat) : Nat :=
  twoAdicVal (node + 1) + threeAdicVal ((node + 1) / 2 ^ twoAdicVal (node + 1)) - 1

/-- The 0-based step index recovered from a short shoot `node`. -/
def redStepIndexOf (node : Nat) : Nat :=
  twoAdicVal (node + 1) - 2

/-- The factor coprime to 6 recovered from a short shoot `node`. -/
def redCoprimeFactorOf (node : Nat) : Nat :=
  let oddPart := (node + 1) / 2 ^ twoAdicVal (node + 1)
  oddPart / 3 ^ threeAdicVal oddPart

/-- Factorization of `node + 1` for a short shoot. -/
theorem shortShoot_factorization {node : Nat} (hShort : isShortShoot node) :
    node + 1 = 2 ^ twoAdicVal (node + 1) *
        3 ^ threeAdicVal ((node + 1) / 2 ^ twoAdicVal (node + 1)) * redCoprimeFactorOf node ∧
      twoAdicVal (node + 1) ≥ 2 ∧
      coprimeToSix (redCoprimeFactorOf node) := by
  unfold isShortShoot at hShort
  have hPos : node + 1 > 0 := by omega
  obtain ⟨hSplitTwo, hOddPart⟩ := twoAdicVal_split hPos
  have hTwoGe : twoAdicVal (node + 1) ≥ 2 := by
    by_cases hGe : twoAdicVal (node + 1) ≥ 2
    · exact hGe
    · exfalso
      -- node + 1 ≡ 0 mod 4, so valuation at least 2
      have hFour : 4 ∣ node + 1 := ⟨(node + 1) / 4, by omega⟩
      have hPow : 2 ^ 2 ∣ node + 1 := by simpa using hFour
      -- if valuation < 2 then 4 does not divide... use contrapositive via oddness
      have hCases : twoAdicVal (node + 1) = 0 ∨ twoAdicVal (node + 1) = 1 := by omega
      rcases hCases with h0 | h1
      · rw [h0, Nat.pow_zero, Nat.one_mul] at hSplitTwo
        have hOddQ := hOddPart
        rw [h0, Nat.pow_zero, Nat.div_one] at hOddQ
        omega
      · rw [h1, Nat.pow_one] at hSplitTwo
        have hOddQ := hOddPart
        rw [h1, Nat.pow_one] at hOddQ
        omega
  let oddPart := (node + 1) / 2 ^ twoAdicVal (node + 1)
  have hOddPartPos : oddPart > 0 := by
    rcases Nat.eq_zero_or_pos oddPart with h0 | h
    · dsimp only [oddPart] at h0 hSplitTwo
      rw [h0, Nat.mul_zero] at hSplitTwo; omega
    · exact h
  obtain ⟨hSplitThree, hNotThree⟩ := threeAdicVal_split hOddPartPos
  have hFactorEq : redCoprimeFactorOf node = oddPart / 3 ^ threeAdicVal oddPart := rfl
  have hFactorPos : redCoprimeFactorOf node > 0 := by
    rw [hFactorEq]
    rcases Nat.eq_zero_or_pos (oddPart / 3 ^ threeAdicVal oddPart) with h0 | h
    · rw [h0, Nat.mul_zero] at hSplitThree; omega
    · exact h
  have hFactorOdd : redCoprimeFactorOf node % 2 = 1 := by
    rw [hFactorEq]
    have hOddPow := pow_three_odd (threeAdicVal oddPart)
    have hProdOdd : oddPart % 2 = 1 := hOddPart
    rw [hSplitThree, Nat.mul_mod] at hProdOdd
    -- odd * x odd implies x odd
    have : (oddPart / 3 ^ threeAdicVal oddPart) % 2 = 0 ∨ (oddPart / 3 ^ threeAdicVal oddPart) % 2 = 1 := by omega
    rcases this with h0 | h1
    · rw [h0] at hProdOdd; omega
    · exact h1
  refine ⟨?_, hTwoGe, hFactorPos, hFactorOdd, ?_⟩
  · rw [hFactorEq]
    calc node + 1 = 2 ^ twoAdicVal (node + 1) * oddPart := hSplitTwo
      _ = 2 ^ twoAdicVal (node + 1) * (3 ^ threeAdicVal oddPart * (oddPart / 3 ^ threeAdicVal oddPart)) := by
        rw [← hSplitThree]
      _ = 2 ^ twoAdicVal (node + 1) * 3 ^ threeAdicVal oddPart * (oddPart / 3 ^ threeAdicVal oddPart) := by
        ac_rfl
  · rw [hFactorEq]; exact hNotThree

/-- Existence (zero gaps): every short shoot is a node of exactly one generated red segment. -/
theorem redRunNode_exists_of_isShortShoot {node : Nat} (hShort : isShortShoot node) :
    ∃ runLength stepIndex coprimeFactor : Nat,
      runLength ≥ 1 ∧ stepIndex < runLength ∧ coprimeToSix coprimeFactor ∧
        redRunNode runLength stepIndex coprimeFactor = node := by
  obtain ⟨hFact, hTwoGe, hCoprime⟩ := shortShoot_factorization hShort
  refine ⟨redRunLengthOf node, redStepIndexOf node, redCoprimeFactorOf node, ?_, ?_, hCoprime, ?_⟩
  · unfold redRunLengthOf
    omega
  · unfold redRunLengthOf redStepIndexOf
    omega
  · unfold redRunNode redRunLengthOf redStepIndexOf
    have hExpTwo : twoAdicVal (node + 1) - 2 + 2 = twoAdicVal (node + 1) := by omega
    have hExpThree :
        twoAdicVal (node + 1) + threeAdicVal ((node + 1) / 2 ^ twoAdicVal (node + 1)) - 1 - 1 -
            (twoAdicVal (node + 1) - 2) =
          threeAdicVal ((node + 1) / 2 ^ twoAdicVal (node + 1)) := by omega
    rw [hExpTwo, hExpThree]
    have hFactorPos : redCoprimeFactorOf node > 0 := hCoprime.1
    omega

/-- Recovered coordinates of a generated red node. -/
theorem redRunNode_coordinates {runLength stepIndex coprimeFactor : Nat}
    (_hLength : runLength ≥ 1) (_hStep : stepIndex < runLength) (hCoprime : coprimeToSix coprimeFactor) :
    twoAdicVal (redRunNode runLength stepIndex coprimeFactor + 1) = stepIndex + 2 ∧
      threeAdicVal ((redRunNode runLength stepIndex coprimeFactor + 1) /
        2 ^ twoAdicVal (redRunNode runLength stepIndex coprimeFactor + 1)) =
          runLength - 1 - stepIndex ∧
      redCoprimeFactorOf (redRunNode runLength stepIndex coprimeFactor) = coprimeFactor := by
  obtain ⟨hPos, hOdd, hNotThree⟩ := hCoprime
  have hAdd := redRunNode_add_one (runLength := runLength) (stepIndex := stepIndex) hPos
  have hOddRest : (3 ^ (runLength - 1 - stepIndex) * coprimeFactor) % 2 = 1 := by
    rw [Nat.mul_mod, pow_three_odd, hOdd]
  have hRewrite : redRunNode runLength stepIndex coprimeFactor + 1 =
      2 ^ (stepIndex + 2) * (3 ^ (runLength - 1 - stepIndex) * coprimeFactor) := by
    rw [hAdd]; ac_rfl
  have hTwo : twoAdicVal (redRunNode runLength stepIndex coprimeFactor + 1) = stepIndex + 2 := by
    rw [hRewrite]
    exact twoAdicVal_pow_two_mul_odd _ hOddRest
  have hDiv : (redRunNode runLength stepIndex coprimeFactor + 1) /
      2 ^ twoAdicVal (redRunNode runLength stepIndex coprimeFactor + 1) =
        3 ^ (runLength - 1 - stepIndex) * coprimeFactor := by
    rw [hTwo, hRewrite]
    exact Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : 0 < 2))
  have hThree : threeAdicVal ((redRunNode runLength stepIndex coprimeFactor + 1) /
      2 ^ twoAdicVal (redRunNode runLength stepIndex coprimeFactor + 1)) =
        runLength - 1 - stepIndex := by
    rw [hDiv]
    exact threeAdicVal_pow_three_mul_coprime _ hNotThree hPos
  refine ⟨hTwo, hThree, ?_⟩
  unfold redCoprimeFactorOf
  dsimp only
  rw [hThree, hDiv]
  exact Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : 0 < 3))

/-- Uniqueness (zero overlaps): the node determines `runLength`, `stepIndex`, and `coprimeFactor`. -/
theorem redRunNode_unique {runLength₁ stepIndex₁ coprimeFactor₁ runLength₂ stepIndex₂ coprimeFactor₂ : Nat}
    (hLength₁ : runLength₁ ≥ 1) (hLength₂ : runLength₂ ≥ 1)
    (hStep₁ : stepIndex₁ < runLength₁) (hStep₂ : stepIndex₂ < runLength₂)
    (hCoprime₁ : coprimeToSix coprimeFactor₁) (hCoprime₂ : coprimeToSix coprimeFactor₂)
    (hEq : redRunNode runLength₁ stepIndex₁ coprimeFactor₁ =
      redRunNode runLength₂ stepIndex₂ coprimeFactor₂) :
    runLength₁ = runLength₂ ∧ stepIndex₁ = stepIndex₂ ∧ coprimeFactor₁ = coprimeFactor₂ := by
  obtain ⟨hTwo₁, hThree₁, hFactor₁⟩ := redRunNode_coordinates hLength₁ hStep₁ hCoprime₁
  obtain ⟨hTwo₂, hThree₂, hFactor₂⟩ := redRunNode_coordinates hLength₂ hStep₂ hCoprime₂
  rw [hEq] at hTwo₁ hThree₁ hFactor₁
  have hStepEq : stepIndex₁ = stepIndex₂ := by omega
  have hLenEq : runLength₁ = runLength₂ := by omega
  have hFactorEq : coprimeFactor₁ = coprimeFactor₂ := by omega
  exact ⟨hLenEq, hStepEq, hFactorEq⟩

/-- The recovered coordinates are the unique coordinates of a short shoot. -/
theorem redRunNode_coordinates_unique {node runLength stepIndex coprimeFactor : Nat}
    (_hShort : isShortShoot node)
    (hLength : runLength ≥ 1) (hStep : stepIndex < runLength) (hCoprime : coprimeToSix coprimeFactor)
    (hEq : redRunNode runLength stepIndex coprimeFactor = node) :
    runLength = redRunLengthOf node ∧ stepIndex = redStepIndexOf node ∧
      coprimeFactor = redCoprimeFactorOf node := by
  obtain ⟨hTwo, hThree, hFactor⟩ := redRunNode_coordinates hLength hStep hCoprime
  rw [hEq] at hTwo hThree hFactor
  unfold redRunLengthOf redStepIndexOf
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-! ## Part C: Boundary Classification -/

/-- Incoming parent of a red-segment start: `(3 * start + 1) / 2 = 2 * 3 ^ runLength * coprimeFactor - 1`. -/
theorem redRunStart_parent_eq {runLength coprimeFactor : Nat}
    (hLength : runLength ≥ 1) (hFactor : coprimeFactor > 0) :
    shortShootParentRaw (redRunStart runLength coprimeFactor) =
      2 * 3 ^ runLength * coprimeFactor - 1 := by
  have hAdd := redRunNode_add_one (runLength := runLength) (stepIndex := 0) hFactor
  rw [← redRunStart_eq_redRunNode_zero] at hAdd
  unfold shortShootParentRaw
  have hStart : redRunStart runLength coprimeFactor + 1 =
      4 * 3 ^ (runLength - 1) * coprimeFactor := by
    rw [hAdd]
    rw [show (0 + 2) = 2 from rfl, Nat.sub_zero]
  have hPow : 3 ^ runLength = 3 * 3 ^ (runLength - 1) := by
    have : runLength = (runLength - 1) + 1 := by omega
    conv => lhs; rw [this]
    rw [Nat.pow_succ]; ac_rfl
  have hProdPos : 4 * 3 ^ (runLength - 1) * coprimeFactor ≥ 4 := by
    have h3 : 3 ^ (runLength - 1) ≥ 1 := Nat.pow_pos (by decide : 0 < 3)
    have : 4 * 3 ^ (runLength - 1) * coprimeFactor ≥ 4 * 1 * 1 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 h3) hFactor
    omega
  have hStartEq : redRunStart runLength coprimeFactor =
      4 * 3 ^ (runLength - 1) * coprimeFactor - 1 := by omega
  have hNumerator : 3 * redRunStart runLength coprimeFactor + 1 =
      2 * (2 * (3 * 3 ^ (runLength - 1)) * coprimeFactor - 1) := by
    have hAssoc : 3 * (4 * 3 ^ (runLength - 1) * coprimeFactor) =
        2 * (2 * (3 * 3 ^ (runLength - 1)) * coprimeFactor) := by
      have : 3 * (4 * 3 ^ (runLength - 1) * coprimeFactor) =
          12 * (3 ^ (runLength - 1) * coprimeFactor) := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc]
        simp only [Nat.mul_assoc, Nat.reduceMul]
      have h2 : 2 * (2 * (3 * 3 ^ (runLength - 1)) * coprimeFactor) =
          12 * (3 ^ (runLength - 1) * coprimeFactor) := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc]
        simp only [Nat.mul_assoc, Nat.reduceMul]
      omega
    have hBig : 2 * (3 * 3 ^ (runLength - 1)) * coprimeFactor ≥ 1 := by omega
    omega
  rw [hNumerator, Nat.mul_div_cancel_left _ (by decide : 0 < 2), hPow]

/-- Incoming handoff alternates: the parent is a seed or a long shoot (never a short shoot). -/
theorem redRunStart_incoming_seed_or_longShoot {runLength coprimeFactor : Nat}
    (hLength : runLength ≥ 1) (hCoprime : coprimeToSix coprimeFactor) :
    isSeed (shortShootParentRaw (redRunStart runLength coprimeFactor)) ∨
      isLongShoot (shortShootParentRaw (redRunStart runLength coprimeFactor)) := by
  rcases redRunStart_parent_longShoot_or_seed hLength hCoprime with h | h
  · exact Or.inr h
  · exact Or.inl h

/-- Outgoing handoff: the end of a red segment is a vine exactly when
`runLength` is odd and `coprimeFactor ≡ 1 (mod 3)`, or `runLength` is even and
`coprimeFactor ≡ 2 (mod 3)`; otherwise it exits to a long shoot. -/
theorem redRunEnd_outgoing_classification {runLength coprimeFactor : Nat}
    (hLength : runLength ≥ 1) (hCoprime : coprimeToSix coprimeFactor) :
    (isVine (redRunNode runLength (runLength - 1) coprimeFactor) ↔
      ((runLength % 2 = 1 ∧ coprimeFactor % 3 = 1) ∨
        (runLength % 2 = 0 ∧ coprimeFactor % 3 = 2))) ∧
    (isLongShootSource (redRunNode runLength (runLength - 1) coprimeFactor) ↔
      ((runLength % 2 = 1 ∧ coprimeFactor % 3 = 2) ∨
        (runLength % 2 = 0 ∧ coprimeFactor % 3 = 1))) := by
  obtain ⟨hPos, hOdd, hNotThree⟩ := hCoprime
  have hEnd := redRunEnd_add_one hLength hPos
  have hEndShort := redRunNode_isShortShoot (runLength := runLength) (stepIndex := runLength - 1) hOdd hPos
  unfold isShortShoot at hEndShort
  have hTwoMod := pow_two_mod_three (runLength + 1)
  -- pow_two_mod_three s : (s % 2 = 0 → 2^s % 3 = 1) ∧ (s % 2 = 1 → 2^s % 3 = 2)
  have hEndMod : (redRunNode runLength (runLength - 1) coprimeFactor + 1) % 3 =
      (2 ^ (runLength + 1) % 3 * (coprimeFactor % 3)) % 3 := by
    rw [hEnd, Nat.mul_mod]
  have hFacMod : coprimeFactor % 3 = 1 ∨ coprimeFactor % 3 = 2 := by omega
  have hLenParity : runLength % 2 = 0 ∨ runLength % 2 = 1 := by omega
  have hEndGe : redRunNode runLength (runLength - 1) coprimeFactor ≥ 3 := by
    have := redRunNode_product_ge_four (runLength := runLength) (stepIndex := runLength - 1) hPos
    omega
  unfold isVine isLongShootSource
  constructor
  · constructor
    · intro hVine
      -- end ≡ 0 mod 3, so end + 1 ≡ 1 mod 3
      have hPlus : (redRunNode runLength (runLength - 1) coprimeFactor + 1) % 3 = 1 := by omega
      rw [hEndMod] at hPlus
      rcases hLenParity with hEven | hOddLen
      · -- runLength even ⇒ runLength + 1 odd ⇒ 2^%3 = 2
        have hPowOdd : (runLength + 1) % 2 = 1 := by omega
        have hP := hTwoMod.2 hPowOdd
        rw [hP] at hPlus
        rcases hFacMod with h1 | h2
        · rw [h1] at hPlus; omega
        · exact Or.inr ⟨hEven, h2⟩
      · have hPowEven : (runLength + 1) % 2 = 0 := by omega
        have hP := hTwoMod.1 hPowEven
        rw [hP] at hPlus
        rcases hFacMod with h1 | h2
        · exact Or.inl ⟨hOddLen, h1⟩
        · rw [h2] at hPlus; omega
    · intro hCase
      have hOddEnd : redRunNode runLength (runLength - 1) coprimeFactor % 2 = 1 := by omega
      rcases hCase with ⟨hOddLen, h1⟩ | ⟨hEven, h2⟩
      · have hPowEven : (runLength + 1) % 2 = 0 := by omega
        have hP := hTwoMod.1 hPowEven
        have : (redRunNode runLength (runLength - 1) coprimeFactor + 1) % 3 = 1 := by
          rw [hEndMod, hP, h1]
        omega
      · have hPowOdd : (runLength + 1) % 2 = 1 := by omega
        have hP := hTwoMod.2 hPowOdd
        have : (redRunNode runLength (runLength - 1) coprimeFactor + 1) % 3 = 1 := by
          rw [hEndMod, hP, h2]
        omega
  · constructor
    · intro hLong
      have hPlus : (redRunNode runLength (runLength - 1) coprimeFactor + 1) % 3 = 2 := by omega
      rw [hEndMod] at hPlus
      rcases hLenParity with hEven | hOddLen
      · have hPowOdd : (runLength + 1) % 2 = 1 := by omega
        have hP := hTwoMod.2 hPowOdd
        rw [hP] at hPlus
        rcases hFacMod with h1 | h2
        · exact Or.inr ⟨hEven, h1⟩
        · rw [h2] at hPlus; omega
      · have hPowEven : (runLength + 1) % 2 = 0 := by omega
        have hP := hTwoMod.1 hPowEven
        rw [hP] at hPlus
        rcases hFacMod with h1 | h2
        · rw [h1] at hPlus; omega
        · exact Or.inl ⟨hOddLen, h2⟩
    · intro hCase
      have hOddEnd : redRunNode runLength (runLength - 1) coprimeFactor % 2 = 1 := by omega
      rcases hCase with ⟨hOddLen, h2⟩ | ⟨hEven, h1⟩
      · have hPowEven : (runLength + 1) % 2 = 0 := by omega
        have hP := hTwoMod.1 hPowEven
        have : (redRunNode runLength (runLength - 1) coprimeFactor + 1) % 3 = 2 := by
          rw [hEndMod, hP, h2]
        omega
      · have hPowOdd : (runLength + 1) % 2 = 1 := by omega
        have hP := hTwoMod.2 hPowOdd
        have : (redRunNode runLength (runLength - 1) coprimeFactor + 1) % 3 = 2 := by
          rw [hEndMod, hP, h1]
        omega

end LeanStructural
