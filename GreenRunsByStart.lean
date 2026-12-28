import RedRunsByStart

/-!
# Green Runs by Start: The Maximal Long-Shoot Segment Bijection

Pure `Nat` formalization of `green-runs-by-start-proof.md`
(sub-site `https://collatz.cumulus-chess.com/plus/#greenruns`), in Goldie's botanical naming.

Every long shoot above 1 (`node > 1 ∧ node % 8 = 1`) lies in exactly one finite maximal green
segment whose start is
`greenRunStart basePower runLength coprimeFactor
  = 2 ^ basePower * 3 ^ (runLength - 1) * coprimeFactor + 1`,
with `basePower ∈ {3, 4}`. The forward long-shoot step is `node ↦ (4 * node - 1) / 3`;
the upward parent is `(3 * node + 1) / 4`.

The node at 0-based `stepIndex` is
`greenRunNode basePower runLength stepIndex coprimeFactor
  = 2 ^ (basePower + 2 * stepIndex) * 3 ^ (runLength - 1 - stepIndex) * coprimeFactor + 1`.
-/

namespace LeanStructural

/-! ## Definitions -/

/-- Node at 0-based `stepIndex` of the maximal green segment. -/
def greenRunNode (basePower runLength stepIndex coprimeFactor : Nat) : Nat :=
  2 ^ (basePower + 2 * stepIndex) * 3 ^ (runLength - 1 - stepIndex) * coprimeFactor + 1

/-- Start of the maximal green segment: `2 ^ basePower * 3 ^ (runLength - 1) * coprimeFactor + 1`. -/
def greenRunStart (basePower runLength coprimeFactor : Nat) : Nat :=
  2 ^ basePower * 3 ^ (runLength - 1) * coprimeFactor + 1

/-- Valid base power of a maximal green segment: `3` (8-times sub-rows) or `4` (16-times sub-rows). -/
def validGreenBasePower (basePower : Nat) : Prop :=
  basePower = 3 ∨ basePower = 4

theorem greenRunStart_eq_greenRunNode_zero (basePower runLength coprimeFactor : Nat) :
    greenRunStart basePower runLength coprimeFactor =
      greenRunNode basePower runLength 0 coprimeFactor := by
  unfold greenRunStart greenRunNode
  rw [Nat.sub_zero, Nat.mul_zero, Nat.add_zero]
  rfl

theorem greenRunNode_sub_one (basePower runLength stepIndex coprimeFactor : Nat) :
    greenRunNode basePower runLength stepIndex coprimeFactor - 1 =
      2 ^ (basePower + 2 * stepIndex) * 3 ^ (runLength - 1 - stepIndex) * coprimeFactor := by
  unfold greenRunNode
  omega

/-! ## Exact green-step transition -/

/-- Exact green-step transition, multiplicative form: `3 * next = 4 * current - 1`. -/
theorem greenRunNode_step_transition {basePower runLength stepIndex coprimeFactor : Nat}
    (hStep : stepIndex + 1 < runLength) :
    3 * greenRunNode basePower runLength (stepIndex + 1) coprimeFactor =
      4 * greenRunNode basePower runLength stepIndex coprimeFactor - 1 := by
  have hNext := greenRunNode_sub_one basePower runLength (stepIndex + 1) coprimeFactor
  have hCur := greenRunNode_sub_one basePower runLength stepIndex coprimeFactor
  have hExpThree : runLength - 1 - stepIndex = (runLength - 1 - (stepIndex + 1)) + 1 := by omega
  have hPowThree : 3 ^ (runLength - 1 - stepIndex) =
      3 ^ (runLength - 1 - (stepIndex + 1)) * 3 := by
    rw [hExpThree]; exact Nat.pow_succ 3 _
  have hPowTwo : 2 ^ (basePower + 2 * (stepIndex + 1)) =
      2 ^ (basePower + 2 * stepIndex) * 4 := by
    rw [show basePower + 2 * (stepIndex + 1) = (basePower + 2 * stepIndex) + 2 by omega,
      Nat.pow_add]
  have hProd :
      3 * (2 ^ (basePower + 2 * (stepIndex + 1)) * 3 ^ (runLength - 1 - (stepIndex + 1)) *
          coprimeFactor) =
        4 * (2 ^ (basePower + 2 * stepIndex) * 3 ^ (runLength - 1 - stepIndex) * coprimeFactor) := by
    rw [hPowTwo, hPowThree]
    ac_rfl
  unfold greenRunNode at *
  omega

/-- Exact green-step transition, division form: the next node is `(4 * current - 1) / 3`. -/
theorem greenRunNode_step_eq_longShootRaw {basePower runLength stepIndex coprimeFactor : Nat}
    (hStep : stepIndex + 1 < runLength) :
    greenRunNode basePower runLength (stepIndex + 1) coprimeFactor =
      longShootRaw (greenRunNode basePower runLength stepIndex coprimeFactor) := by
  have hTrans := greenRunNode_step_transition (basePower := basePower)
    (coprimeFactor := coprimeFactor) hStep
  unfold longShootRaw
  omega

/-- Inverse form: the current node is the upward parent `(3 * next + 1) / 4` of the next node. -/
theorem greenRunNode_eq_longShootParentRaw {basePower runLength stepIndex coprimeFactor : Nat}
    (hStep : stepIndex + 1 < runLength) :
    greenRunNode basePower runLength stepIndex coprimeFactor =
      longShootParentRaw (greenRunNode basePower runLength (stepIndex + 1) coprimeFactor) := by
  have hTrans := greenRunNode_step_transition (basePower := basePower)
    (coprimeFactor := coprimeFactor) hStep
  unfold longShootParentRaw
  omega

/-- Every node of a green segment with valid base power is a long shoot (`1 mod 8`) above 1. -/
theorem greenRunNode_isLongShoot {basePower runLength stepIndex coprimeFactor : Nat}
    (hBase : validGreenBasePower basePower) (hCoprime : coprimeToSix coprimeFactor) :
    isLongShoot (greenRunNode basePower runLength stepIndex coprimeFactor) ∧
      greenRunNode basePower runLength stepIndex coprimeFactor > 1 := by
  obtain ⟨hPos, hOdd, _⟩ := hCoprime
  have hOddRest : (3 ^ (runLength - 1 - stepIndex) * coprimeFactor) % 2 = 1 := by
    rw [Nat.mul_mod, pow_three_odd, hOdd]
  have hEight : 2 ^ (basePower + 2 * stepIndex) =
      8 * 2 ^ (basePower - 3 + 2 * stepIndex) := by
    have hSplit : basePower + 2 * stepIndex = 3 + (basePower - 3 + 2 * stepIndex) := by
      unfold validGreenBasePower at hBase; omega
    rw [hSplit, Nat.pow_add]
  have hProduct : 2 ^ (basePower + 2 * stepIndex) * 3 ^ (runLength - 1 - stepIndex) *
      coprimeFactor = 8 * (2 ^ (basePower - 3 + 2 * stepIndex) *
        (3 ^ (runLength - 1 - stepIndex) * coprimeFactor)) := by
    rw [hEight]; ac_rfl
  have hPowPos : 2 ^ (basePower - 3 + 2 * stepIndex) ≥ 1 := Nat.pow_pos (by decide : 0 < 2)
  have hRestPos : 3 ^ (runLength - 1 - stepIndex) * coprimeFactor ≥ 1 :=
    Nat.mul_pos (Nat.pow_pos (by decide : 0 < 3)) hPos
  have hInner : 2 ^ (basePower - 3 + 2 * stepIndex) *
      (3 ^ (runLength - 1 - stepIndex) * coprimeFactor) ≥ 1 := Nat.mul_le_mul hPowPos hRestPos
  unfold isLongShoot greenRunNode
  omega

/-! ## Start minimality and end maximality -/

/-- The exponent of 2 in `start - 1` of a green segment is exactly the base power. -/
theorem greenRunStart_twoAdicVal {basePower runLength coprimeFactor : Nat}
    (hCoprime : coprimeToSix coprimeFactor) :
    twoAdicVal (greenRunStart basePower runLength coprimeFactor - 1) = basePower := by
  obtain ⟨_, hOdd, _⟩ := hCoprime
  have hSub : greenRunStart basePower runLength coprimeFactor - 1 =
      2 ^ basePower * (3 ^ (runLength - 1) * coprimeFactor) := by
    unfold greenRunStart; rw [Nat.add_sub_cancel]; ac_rfl
  rw [hSub]
  apply twoAdicVal_pow_two_mul_odd
  rw [Nat.mul_mod, pow_three_odd, hOdd]

/-- Start minimality: the upward parent `(3 * start + 1) / 4` of a green-segment start is not a
long shoot, so no long shoot steps forward into the start. -/
theorem greenRunStart_no_prior_green_step {basePower runLength coprimeFactor : Nat}
    (hBase : validGreenBasePower basePower) (hCoprime : coprimeToSix coprimeFactor) :
    ¬ isLongShoot (longShootParentRaw (greenRunStart basePower runLength coprimeFactor)) := by
  obtain ⟨hPos, hOdd, _⟩ := hCoprime
  have hOddRest : (3 ^ (runLength - 1) * coprimeFactor) % 2 = 1 := by
    rw [Nat.mul_mod, pow_three_odd, hOdd]
  unfold longShootParentRaw isLongShoot greenRunStart
  unfold validGreenBasePower at hBase
  rcases hBase with hThree | hFour
  · subst hThree
    have hProduct : 2 ^ 3 * 3 ^ (runLength - 1) * coprimeFactor =
        8 * (3 ^ (runLength - 1) * coprimeFactor) := by ac_rfl
    rw [hProduct]
    omega
  · subst hFour
    have hProduct : 2 ^ 4 * 3 ^ (runLength - 1) * coprimeFactor =
        16 * (3 ^ (runLength - 1) * coprimeFactor) := by ac_rfl
    rw [hProduct]
    omega

/-- End of the segment: `end - 1 = 2 ^ (basePower + 2 * (runLength - 1)) * coprimeFactor`. -/
theorem greenRunEnd_sub_one (basePower runLength coprimeFactor : Nat) :
    greenRunNode basePower runLength (runLength - 1) coprimeFactor - 1 =
      2 ^ (basePower + 2 * (runLength - 1)) * coprimeFactor := by
  rw [greenRunNode_sub_one]
  have hZero : runLength - 1 - (runLength - 1) = 0 := by omega
  rw [hZero, Nat.pow_zero, Nat.mul_one]

/-- End maximality: `end - 1` is not divisible by 3, so no further long-shoot step is possible
and the segment has exact finite length `runLength`. -/
theorem greenRunEnd_no_further_green_step {basePower runLength coprimeFactor : Nat}
    (hCoprime : coprimeToSix coprimeFactor) :
    (greenRunNode basePower runLength (runLength - 1) coprimeFactor - 1) % 3 ≠ 0 ∧
      longShoot (greenRunNode basePower runLength (runLength - 1) coprimeFactor) = none := by
  obtain ⟨_, _, hNotThree⟩ := hCoprime
  have hEnd := greenRunEnd_sub_one basePower runLength coprimeFactor
  have hNotDvd : (greenRunNode basePower runLength (runLength - 1) coprimeFactor - 1) % 3 ≠ 0 := by
    rw [hEnd, Nat.mul_mod]
    have hTwo := pow_two_not_dvd_three (basePower + 2 * (runLength - 1))
    have hTwoMod : 2 ^ (basePower + 2 * (runLength - 1)) % 3 = 1 ∨
        2 ^ (basePower + 2 * (runLength - 1)) % 3 = 2 := by omega
    have hFacMod : coprimeFactor % 3 = 1 ∨ coprimeFactor % 3 = 2 := by omega
    rcases hTwoMod with h | h <;> rcases hFacMod with g | g <;> rw [h, g] <;> decide
  refine ⟨hNotDvd, ?_⟩
  unfold longShoot
  have hCond : ¬ ((greenRunNode basePower runLength (runLength - 1) coprimeFactor) % 2 = 1 ∧
      (greenRunNode basePower runLength (runLength - 1) coprimeFactor) % 3 = 1 ∧
      (greenRunNode basePower runLength (runLength - 1) coprimeFactor) ≥ 5) := by
    omega
  simp [hCond]

/-- Interior nodes (before the end) do admit the next long-shoot step. -/
theorem greenRunNode_interior_longShoot_step {basePower runLength stepIndex coprimeFactor : Nat}
    (hBase : validGreenBasePower basePower) (hCoprime : coprimeToSix coprimeFactor)
    (hStep : stepIndex + 1 < runLength) :
    longShoot (greenRunNode basePower runLength stepIndex coprimeFactor) =
      some (greenRunNode basePower runLength (stepIndex + 1) coprimeFactor) := by
  have hNext := greenRunNode_step_eq_longShootRaw (basePower := basePower)
    (coprimeFactor := coprimeFactor) hStep
  have hSub := greenRunNode_sub_one basePower runLength stepIndex coprimeFactor
  obtain ⟨hLong, hGt⟩ := greenRunNode_isLongShoot (runLength := runLength) (stepIndex := stepIndex)
    hBase hCoprime
  unfold isLongShoot at hLong
  have hThreeDvd : (greenRunNode basePower runLength stepIndex coprimeFactor - 1) % 3 = 0 := by
    rw [hSub]
    have hExp : runLength - 1 - stepIndex = (runLength - 1 - stepIndex - 1) + 1 := by omega
    have hPowThree : 3 ^ (runLength - 1 - stepIndex) =
        3 ^ (runLength - 1 - stepIndex - 1) * 3 := by
      rw [hExp]; exact Nat.pow_succ 3 _
    rw [hPowThree]
    have : 2 ^ (basePower + 2 * stepIndex) * (3 ^ (runLength - 1 - stepIndex - 1) * 3) *
        coprimeFactor = 3 * (2 ^ (basePower + 2 * stepIndex) *
          3 ^ (runLength - 1 - stepIndex - 1) * coprimeFactor) := by ac_rfl
    rw [this]
    omega
  unfold longShoot
  have hCond : (greenRunNode basePower runLength stepIndex coprimeFactor) % 2 = 1 ∧
      (greenRunNode basePower runLength stepIndex coprimeFactor) % 3 = 1 ∧
      (greenRunNode basePower runLength stepIndex coprimeFactor) ≥ 5 := by
    omega
  simp [hCond, ← hNext]

/-! ## Existence and uniqueness -/

/-- The base power recovered from a long shoot `node`. -/
def greenBasePowerOf (node : Nat) : Nat :=
  if twoAdicVal (node - 1) % 2 = 1 then 3 else 4

/-- The 0-based step index recovered from a long shoot `node`. -/
def greenStepIndexOf (node : Nat) : Nat :=
  (twoAdicVal (node - 1) - greenBasePowerOf node) / 2

/-- The run length recovered from a long shoot `node`. -/
def greenRunLengthOf (node : Nat) : Nat :=
  threeAdicVal ((node - 1) / 2 ^ twoAdicVal (node - 1)) + greenStepIndexOf node + 1

/-- The factor coprime to 6 recovered from a long shoot `node`. -/
def greenCoprimeFactorOf (node : Nat) : Nat :=
  let oddPart := (node - 1) / 2 ^ twoAdicVal (node - 1)
  oddPart / 3 ^ threeAdicVal oddPart

/-- Factorization of `node - 1` for a long shoot above 1. -/
theorem longShoot_factorization {node : Nat} (hGt : node > 1) (hLong : isLongShoot node) :
    node - 1 = 2 ^ twoAdicVal (node - 1) *
        3 ^ threeAdicVal ((node - 1) / 2 ^ twoAdicVal (node - 1)) * greenCoprimeFactorOf node ∧
      twoAdicVal (node - 1) ≥ 3 ∧
      coprimeToSix (greenCoprimeFactorOf node) := by
  unfold isLongShoot at hLong
  have hPos : node - 1 > 0 := by omega
  obtain ⟨hSplitTwo, hOddPart⟩ := twoAdicVal_split hPos
  have hEight : 8 ∣ node - 1 := ⟨(node - 1) / 8, by omega⟩
  have hTwoGe : twoAdicVal (node - 1) ≥ 3 := by
    by_cases hGe : twoAdicVal (node - 1) ≥ 3
    · exact hGe
    · exfalso
      have hCases : twoAdicVal (node - 1) = 0 ∨ twoAdicVal (node - 1) = 1 ∨
          twoAdicVal (node - 1) = 2 := by omega
      rcases hCases with h0 | h1 | h2
      · rw [h0, Nat.pow_zero, Nat.one_mul] at hSplitTwo
        have hOddQ := hOddPart
        rw [h0, Nat.pow_zero, Nat.div_one] at hOddQ
        omega
      · rw [h1, Nat.pow_one] at hSplitTwo
        have hOddQ := hOddPart
        rw [h1, Nat.pow_one] at hOddQ
        omega
      · rw [h2] at hSplitTwo
        have hOddQ := hOddPart
        rw [h2] at hOddQ
        have hFour : 2 ^ 2 = 4 := rfl
        rw [hFour] at hSplitTwo hOddQ
        omega
  let oddPart := (node - 1) / 2 ^ twoAdicVal (node - 1)
  have hOddPartPos : oddPart > 0 := by
    rcases Nat.eq_zero_or_pos oddPart with h0 | h
    · dsimp only [oddPart] at h0 hSplitTwo
      rw [h0, Nat.mul_zero] at hSplitTwo; omega
    · exact h
  obtain ⟨hSplitThree, hNotThree⟩ := threeAdicVal_split hOddPartPos
  have hFactorEq : greenCoprimeFactorOf node = oddPart / 3 ^ threeAdicVal oddPart := rfl
  have hFactorPos : greenCoprimeFactorOf node > 0 := by
    rw [hFactorEq]
    rcases Nat.eq_zero_or_pos (oddPart / 3 ^ threeAdicVal oddPart) with h0 | h
    · rw [h0, Nat.mul_zero] at hSplitThree; omega
    · exact h
  have hFactorOdd : greenCoprimeFactorOf node % 2 = 1 := by
    rw [hFactorEq]
    have hOddPow := pow_three_odd (threeAdicVal oddPart)
    have hProdOdd : oddPart % 2 = 1 := hOddPart
    rw [hSplitThree, Nat.mul_mod] at hProdOdd
    have : (oddPart / 3 ^ threeAdicVal oddPart) % 2 = 0 ∨
        (oddPart / 3 ^ threeAdicVal oddPart) % 2 = 1 := by omega
    rcases this with h0 | h1
    · rw [h0] at hProdOdd; omega
    · exact h1
  refine ⟨?_, hTwoGe, hFactorPos, hFactorOdd, ?_⟩
  · rw [hFactorEq]
    calc node - 1 = 2 ^ twoAdicVal (node - 1) * oddPart := hSplitTwo
      _ = 2 ^ twoAdicVal (node - 1) *
          (3 ^ threeAdicVal oddPart * (oddPart / 3 ^ threeAdicVal oddPart)) := by
        rw [← hSplitThree]
      _ = 2 ^ twoAdicVal (node - 1) * 3 ^ threeAdicVal oddPart *
          (oddPart / 3 ^ threeAdicVal oddPart) := by
        ac_rfl
  · rw [hFactorEq]; exact hNotThree

/-- The recovered base power is 3 or 4, and `basePower + 2 * stepIndex` is the exponent of 2. -/
theorem greenBasePowerOf_spec {node : Nat} (hThree : twoAdicVal (node - 1) ≥ 3) :
    validGreenBasePower (greenBasePowerOf node) ∧
      greenBasePowerOf node + 2 * greenStepIndexOf node = twoAdicVal (node - 1) := by
  unfold validGreenBasePower greenStepIndexOf greenBasePowerOf
  by_cases hOddExp : twoAdicVal (node - 1) % 2 = 1
  · simp only [hOddExp, ↓reduceIte]
    constructor
    · trivial
    · omega
  · simp only [hOddExp, ↓reduceIte]
    constructor
    · trivial
    · omega

/-- Existence (zero gaps): every long shoot above 1 is a node of a generated green segment. -/
theorem greenRunNode_exists_of_isLongShoot {node : Nat} (hGt : node > 1) (hLong : isLongShoot node) :
    ∃ basePower runLength stepIndex coprimeFactor : Nat,
      validGreenBasePower basePower ∧ runLength ≥ 1 ∧ stepIndex < runLength ∧
        coprimeToSix coprimeFactor ∧
        greenRunNode basePower runLength stepIndex coprimeFactor = node := by
  obtain ⟨hFact, hTwoGe, hCoprime⟩ := longShoot_factorization hGt hLong
  obtain ⟨hBase, hExp⟩ := greenBasePowerOf_spec (node := node) hTwoGe
  refine ⟨greenBasePowerOf node, greenRunLengthOf node, greenStepIndexOf node,
    greenCoprimeFactorOf node, hBase, ?_, ?_, hCoprime, ?_⟩
  · unfold greenRunLengthOf; omega
  · unfold greenRunLengthOf; omega
  · unfold greenRunNode greenRunLengthOf
    have hExpThree :
        threeAdicVal ((node - 1) / 2 ^ twoAdicVal (node - 1)) + greenStepIndexOf node + 1 - 1 -
            greenStepIndexOf node =
          threeAdicVal ((node - 1) / 2 ^ twoAdicVal (node - 1)) := by omega
    rw [hExp, hExpThree]
    omega

/-- Recovered coordinates of a generated green node. -/
theorem greenRunNode_coordinates {basePower runLength stepIndex coprimeFactor : Nat}
    (hBase : validGreenBasePower basePower) (_hStep : stepIndex < runLength)
    (hCoprime : coprimeToSix coprimeFactor) :
    twoAdicVal (greenRunNode basePower runLength stepIndex coprimeFactor - 1) =
        basePower + 2 * stepIndex ∧
      threeAdicVal ((greenRunNode basePower runLength stepIndex coprimeFactor - 1) /
        2 ^ twoAdicVal (greenRunNode basePower runLength stepIndex coprimeFactor - 1)) =
          runLength - 1 - stepIndex ∧
      greenBasePowerOf (greenRunNode basePower runLength stepIndex coprimeFactor) = basePower ∧
      greenStepIndexOf (greenRunNode basePower runLength stepIndex coprimeFactor) = stepIndex ∧
      greenCoprimeFactorOf (greenRunNode basePower runLength stepIndex coprimeFactor) =
        coprimeFactor := by
  obtain ⟨hPos, hOdd, hNotThree⟩ := hCoprime
  have hSub := greenRunNode_sub_one basePower runLength stepIndex coprimeFactor
  have hOddRest : (3 ^ (runLength - 1 - stepIndex) * coprimeFactor) % 2 = 1 := by
    rw [Nat.mul_mod, pow_three_odd, hOdd]
  have hRewrite : greenRunNode basePower runLength stepIndex coprimeFactor - 1 =
      2 ^ (basePower + 2 * stepIndex) * (3 ^ (runLength - 1 - stepIndex) * coprimeFactor) := by
    rw [hSub]; ac_rfl
  have hTwo : twoAdicVal (greenRunNode basePower runLength stepIndex coprimeFactor - 1) =
      basePower + 2 * stepIndex := by
    rw [hRewrite]
    exact twoAdicVal_pow_two_mul_odd _ hOddRest
  have hDiv : (greenRunNode basePower runLength stepIndex coprimeFactor - 1) /
      2 ^ twoAdicVal (greenRunNode basePower runLength stepIndex coprimeFactor - 1) =
        3 ^ (runLength - 1 - stepIndex) * coprimeFactor := by
    rw [hTwo, hRewrite]
    exact Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : 0 < 2))
  have hThree : threeAdicVal ((greenRunNode basePower runLength stepIndex coprimeFactor - 1) /
      2 ^ twoAdicVal (greenRunNode basePower runLength stepIndex coprimeFactor - 1)) =
        runLength - 1 - stepIndex := by
    rw [hDiv]
    exact threeAdicVal_pow_three_mul_coprime _ hNotThree hPos
  have hBaseRecovered :
      greenBasePowerOf (greenRunNode basePower runLength stepIndex coprimeFactor) = basePower := by
    unfold greenBasePowerOf
    rw [hTwo]
    unfold validGreenBasePower at hBase
    rcases hBase with h | h
    · have hOddExp : (basePower + 2 * stepIndex) % 2 = 1 := by omega
      simp [h]
    · have hEvenExp : ¬ (basePower + 2 * stepIndex) % 2 = 1 := by omega
      simp [h]
  have hStepRecovered :
      greenStepIndexOf (greenRunNode basePower runLength stepIndex coprimeFactor) = stepIndex := by
    unfold greenStepIndexOf
    rw [hBaseRecovered, hTwo]
    omega
  refine ⟨hTwo, hThree, hBaseRecovered, hStepRecovered, ?_⟩
  unfold greenCoprimeFactorOf
  dsimp only
  rw [hThree, hDiv]
  exact Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : 0 < 3))

/-- Uniqueness (zero overlaps): the node determines `basePower`, `runLength`, `stepIndex`,
and `coprimeFactor`. -/
theorem greenRunNode_unique
    {basePower₁ runLength₁ stepIndex₁ coprimeFactor₁
      basePower₂ runLength₂ stepIndex₂ coprimeFactor₂ : Nat}
    (hBase₁ : validGreenBasePower basePower₁) (hBase₂ : validGreenBasePower basePower₂)
    (hStep₁ : stepIndex₁ < runLength₁) (hStep₂ : stepIndex₂ < runLength₂)
    (hCoprime₁ : coprimeToSix coprimeFactor₁) (hCoprime₂ : coprimeToSix coprimeFactor₂)
    (hEq : greenRunNode basePower₁ runLength₁ stepIndex₁ coprimeFactor₁ =
      greenRunNode basePower₂ runLength₂ stepIndex₂ coprimeFactor₂) :
    basePower₁ = basePower₂ ∧ runLength₁ = runLength₂ ∧ stepIndex₁ = stepIndex₂ ∧
      coprimeFactor₁ = coprimeFactor₂ := by
  obtain ⟨_, hThree₁, hBaseR₁, hStepR₁, hFactor₁⟩ :=
    greenRunNode_coordinates hBase₁ hStep₁ hCoprime₁
  obtain ⟨_, hThree₂, hBaseR₂, hStepR₂, hFactor₂⟩ :=
    greenRunNode_coordinates hBase₂ hStep₂ hCoprime₂
  rw [hEq] at hThree₁ hBaseR₁ hStepR₁ hFactor₁
  refine ⟨by omega, by omega, by omega, by omega⟩

/-! ## Boundary classification -/

/-- Incoming handoff: `basePower = 3` gives a short-shoot (red) parent. -/
theorem greenRunStart_incoming_shortShoot {runLength coprimeFactor : Nat}
    (hCoprime : coprimeToSix coprimeFactor) :
    isShortShoot (longShootParentRaw (greenRunStart 3 runLength coprimeFactor)) := by
  obtain ⟨_, hOdd, _⟩ := hCoprime
  have hOddRest : (3 ^ (runLength - 1) * coprimeFactor) % 2 = 1 := by
    rw [Nat.mul_mod, pow_three_odd, hOdd]
  unfold longShootParentRaw isShortShoot greenRunStart
  have hProduct : 2 ^ 3 * 3 ^ (runLength - 1) * coprimeFactor =
      8 * (3 ^ (runLength - 1) * coprimeFactor) := by ac_rfl
  rw [hProduct]
  omega

/-- Incoming handoff: `basePower = 4` gives a blue seed parent. -/
theorem greenRunStart_incoming_seed {runLength coprimeFactor : Nat}
    (hCoprime : coprimeToSix coprimeFactor) :
    isSeed (longShootParentRaw (greenRunStart 4 runLength coprimeFactor)) := by
  obtain ⟨_, hOdd, _⟩ := hCoprime
  have hOddRest : (3 ^ (runLength - 1) * coprimeFactor) % 2 = 1 := by
    rw [Nat.mul_mod, pow_three_odd, hOdd]
  unfold longShootParentRaw isSeed greenRunStart
  have hProduct : 2 ^ 4 * 3 ^ (runLength - 1) * coprimeFactor =
      16 * (3 ^ (runLength - 1) * coprimeFactor) := by ac_rfl
  rw [hProduct]
  omega

/-- Outgoing handoff for `basePower = 3`: vine exactly on `coprimeFactor ≡ 1 (mod 3)`
(`6 * row + 1`), short-shoot source exactly on `coprimeFactor ≡ 2 (mod 3)` (`6 * row - 1`). -/
theorem greenRunEnd_outgoing_basePower_three {runLength coprimeFactor : Nat}
    (hCoprime : coprimeToSix coprimeFactor) :
    (isVine (greenRunNode 3 runLength (runLength - 1) coprimeFactor) ↔ coprimeFactor % 3 = 1) ∧
    (isShortShootSource (greenRunNode 3 runLength (runLength - 1) coprimeFactor) ↔
      coprimeFactor % 3 = 2) := by
  obtain ⟨hPos, hOdd, hNotThree⟩ := hCoprime
  have hEnd := greenRunEnd_sub_one 3 runLength coprimeFactor
  have hLongMod : greenRunNode 3 runLength (runLength - 1) coprimeFactor % 8 = 1 := by
    have hEndLong := greenRunNode_isLongShoot (basePower := 3) (runLength := runLength)
      (stepIndex := runLength - 1) (hBase := Or.inl rfl) (hCoprime := ⟨hPos, hOdd, hNotThree⟩)
    exact hEndLong.1
  have hMod : (greenRunNode 3 runLength (runLength - 1) coprimeFactor - 1) % 3 =
      (2 * (coprimeFactor % 3)) % 3 := by
    rw [hEnd, Nat.mul_mod]
    have hPow : 2 ^ (3 + 2 * (runLength - 1)) % 3 = 2 := by
      have hSplit : 2 ^ (3 + 2 * (runLength - 1)) = 8 * 4 ^ (runLength - 1) := by
        rw [show 3 + 2 * (runLength - 1) = 3 + 2 * (runLength - 1) from rfl, Nat.pow_add,
          Nat.pow_mul]
      rw [hSplit, Nat.mul_mod, pow_four_mod_three]
    rw [hPow]
  unfold isVine isShortShootSource
  omega

/-- Outgoing handoff for `basePower = 4`: vine exactly on `coprimeFactor ≡ 2 (mod 3)`
(`6 * row - 1`), short-shoot source exactly on `coprimeFactor ≡ 1 (mod 3)` (`6 * row + 1`). -/
theorem greenRunEnd_outgoing_basePower_four {runLength coprimeFactor : Nat}
    (hCoprime : coprimeToSix coprimeFactor) :
    (isVine (greenRunNode 4 runLength (runLength - 1) coprimeFactor) ↔ coprimeFactor % 3 = 2) ∧
    (isShortShootSource (greenRunNode 4 runLength (runLength - 1) coprimeFactor) ↔
      coprimeFactor % 3 = 1) := by
  obtain ⟨hPos, hOdd, hNotThree⟩ := hCoprime
  have hEnd := greenRunEnd_sub_one 4 runLength coprimeFactor
  have hLongMod : greenRunNode 4 runLength (runLength - 1) coprimeFactor % 8 = 1 := by
    have hEndLong := greenRunNode_isLongShoot (basePower := 4) (runLength := runLength)
      (stepIndex := runLength - 1) (hBase := Or.inr rfl) (hCoprime := ⟨hPos, hOdd, hNotThree⟩)
    exact hEndLong.1
  have hMod : (greenRunNode 4 runLength (runLength - 1) coprimeFactor - 1) % 3 =
      coprimeFactor % 3 := by
    rw [hEnd, Nat.mul_mod]
    have hPow : 2 ^ (4 + 2 * (runLength - 1)) % 3 = 1 := by
      have hSplit : 2 ^ (4 + 2 * (runLength - 1)) = 16 * 4 ^ (runLength - 1) := by
        rw [Nat.pow_add, Nat.pow_mul]
      rw [hSplit, Nat.mul_mod, pow_four_mod_three]
    rw [hPow]
    omega
  unfold isVine isShortShootSource
  omega

end LeanStructural
