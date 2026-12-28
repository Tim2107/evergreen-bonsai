import OddLineComposition

/-!
# Joints and Vines: Reading Segment Lengths and Vine Endings from the Joints Alone

Pure \`Nat\` formalization in Goldie's botanical naming.

A **joint** is the last node of a segment that hands off to a segment of the other colour:
- a **red → green joint** is the end of a red segment that continues with a long shoot; it is a
  short shoot (\`3 mod 4\`) and a long-shoot source (\`1 mod 3\`), i.e. \`joint % 12 = 7\`;
- a **green → red joint** is the end of a green segment that continues with a short shoot; it is a
  long shoot (\`1 mod 8\`) and a short-shoot source (\`2 mod 3\`), i.e. \`joint % 24 = 17\`.

From the joint value alone one reads, without stepping:
- the length of the incoming segment (from the power of 2) and of the outgoing segment
  (from the power of 3);
- whether the outgoing segment ends at a vine or at the next joint;
- for continuing joints, the exact value of the next joint.
-/
namespace LeanStructural

/-! ## Joint predicates -/
/-- Red → green joint: end of a red segment that hands off to a green segment. -/
def isRedToGreenJoint (joint : Nat) : Prop :=
  joint % 12 = 7

/-- Green → red joint: end of a green segment that hands off to a red segment. -/
def isGreenToRedJoint (joint : Nat) : Prop :=
  joint % 24 = 17

/-- Structural reading: a red → green joint is a short shoot that is a long-shoot source. -/
theorem isRedToGreenJoint_iff (joint : Nat) :
    isRedToGreenJoint joint ↔ isShortShoot joint ∧ isLongShootSource joint := by
  unfold isRedToGreenJoint isShortShoot isLongShootSource
  omega

/-- Structural reading: a green → red joint is a long shoot that is a short-shoot source. -/
theorem isGreenToRedJoint_iff (joint : Nat) :
    isGreenToRedJoint joint ↔ isLongShoot joint ∧ isShortShootSource joint := by
  unfold isGreenToRedJoint isLongShoot isShortShootSource
  omega

theorem redToGreenJoint_eq_row (joint : Nat) :
    isRedToGreenJoint joint ↔ ∃ row, joint = 12 * row + 7 := by
  unfold isRedToGreenJoint
  constructor
  · intro h; exact ⟨joint / 12, by omega⟩
  · rintro ⟨row, rfl⟩; omega

theorem greenToRedJoint_eq_row (joint : Nat) :
    isGreenToRedJoint joint ↔ ∃ row, joint = 24 * row + 17 := by
  unfold isGreenToRedJoint
  constructor
  · intro h; exact ⟨joint / 24, by omega⟩
  · rintro ⟨row, rfl⟩; omega

/-! ## Valuation helpers -/
/-- \`twoAdicVal (2 * oddPart) = 1\` for odd \`oddPart\`. -/
theorem twoAdicVal_two_mul_of_odd {oddPart : Nat} (hOdd : oddPart % 2 = 1) :
    twoAdicVal (2 * oddPart) = 1 := by
  have h := twoAdicVal_pow_two_mul_odd 1 hOdd
  rwa [Nat.pow_one] at h

/-- The exponent of 3 in \`2 * 3 ^ exponent * coprimeFactor\` is \`exponent\`. -/
theorem threeAdicVal_two_mul_pow_three_mul {exponent coprimeFactor : Nat}
    (hCoprime : coprimeToSix coprimeFactor) :
    threeAdicVal (2 * 3 ^ exponent * coprimeFactor) = exponent := by
  obtain ⟨hPos, _, hNotThree⟩ := hCoprime
  have hRewrite : 2 * 3 ^ exponent * coprimeFactor = 3 ^ exponent * (2 * coprimeFactor) := by
    ac_rfl
  rw [hRewrite]
  apply threeAdicVal_pow_three_mul_coprime
  · rw [Nat.mul_mod]
    have : coprimeFactor % 3 = 1 ∨ coprimeFactor % 3 = 2 := by omega
    rcases this with h | h <;> rw [h] <;> decide
  · omega

/-- The exponent of 2 in \`2 ^ exponent * oddPart * 3 ^ threeExponent\` with \`oddPart\` odd is
\`exponent\`. -/
theorem twoAdicVal_pow_two_mul_odd_mul_pow_three (exponent : Nat) {oddPart : Nat}
    (hOdd : oddPart % 2 = 1) (threeExponent : Nat) :
    twoAdicVal (2 ^ exponent * oddPart * 3 ^ threeExponent) = exponent := by
  have hRewrite : 2 ^ exponent * oddPart * 3 ^ threeExponent =
      2 ^ exponent * (oddPart * 3 ^ threeExponent) := by ac_rfl
  rw [hRewrite]
  apply twoAdicVal_pow_two_mul_odd
  rw [Nat.mul_mod, hOdd, pow_three_odd]

/-- \`3 ^ exponent % 12\` is \`3\` for odd exponents and \`9\` for even exponents at least 2. -/
theorem pow_three_mod_twelve (exponent : Nat) :
    (exponent % 2 = 1 → 3 ^ exponent % 12 = 3) ∧
    (exponent % 2 = 0 → exponent ≥ 2 → 3 ^ exponent % 12 = 9) := by
  induction exponent with
  | zero =>
    constructor
    · intro h; omega
    · intro _ h; omega
  | succ exponent ih =>
    constructor
    · intro hOdd
      have hEven : exponent % 2 = 0 := by omega
      rw [Nat.pow_succ, Nat.mul_mod]
      by_cases hZero : exponent = 0
      · subst hZero; decide
      · rw [ih.2 hEven (by omega)]
    · intro hEven _
      have hOdd : exponent % 2 = 1 := by omega
      rw [Nat.pow_succ, Nat.mul_mod, ih.1 hOdd]

/-! ## Forward walk helpers -/
theorem limbForwardStep_eq_some_longShootRaw {node : Nat}
    (hOdd : node % 2 = 1) (hMod : node % 3 = 1) (hGe : node ≥ 5) :
    limbForwardStep node = some (longShootRaw node) := by
  rw [limbForwardStep_long (by omega)]
  unfold longShoot
  have hCond : node % 2 = 1 ∧ node % 3 = 1 ∧ node ≥ 5 := ⟨hOdd, hMod, hGe⟩
  simp [hCond]

theorem limbForwardStep_eq_some_shortShootRaw {node : Nat}
    (hOdd : node % 2 = 1) (hMod : node % 3 = 2) :
    limbForwardStep node = some (shortShootRaw node) := by
  rw [limbForwardStep_short hMod]
  unfold shortShoot
  have hCond : node % 2 = 1 ∧ node % 3 = 2 := ⟨hOdd, hMod⟩
  simp [hCond]

/-- Node reached after \`stepCount\` green steps from the red → green joint
\`2 * 3 ^ greenSteps * coprimeFactor + 1\` (for \`1 ≤ stepCount ≤ greenSteps\`):
\`2 ^ (1 + 2 * stepCount) * 3 ^ (greenSteps - stepCount) * coprimeFactor + 1\`. -/
def greenWalkNode (greenSteps stepCount coprimeFactor : Nat) : Nat :=
  2 ^ (1 + 2 * stepCount) * 3 ^ (greenSteps - stepCount) * coprimeFactor + 1

/-- Node reached after \`stepCount\` red steps from the green → red joint
\`2 * 3 ^ redSteps * coprimeFactor - 1\`:
\`2 ^ (stepCount + 1) * 3 ^ (redSteps - stepCount) * coprimeFactor - 1\`. -/
def redWalkNode (redSteps stepCount coprimeFactor : Nat) : Nat :=
  2 ^ (stepCount + 1) * 3 ^ (redSteps - stepCount) * coprimeFactor - 1

theorem greenWalkNode_product_pos {greenSteps stepCount coprimeFactor : Nat}
    (hPos : coprimeFactor > 0) :
    2 ^ (1 + 2 * stepCount) * 3 ^ (greenSteps - stepCount) * coprimeFactor > 0 :=
  Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) hPos

theorem redWalkNode_product_ge {redSteps stepCount coprimeFactor : Nat}
    (hPos : coprimeFactor > 0) :
    2 ^ (stepCount + 1) * 3 ^ (redSteps - stepCount) * coprimeFactor ≥ 2 := by
  have hTwo : 2 ^ (stepCount + 1) ≥ 2 := by
    have : 2 ^ (stepCount + 1) = 2 * 2 ^ stepCount := by rw [Nat.pow_succ]; ac_rfl
    have : 2 ^ stepCount ≥ 1 := Nat.pow_pos (by decide)
    omega
  have hThree : 3 ^ (redSteps - stepCount) ≥ 1 := Nat.pow_pos (by decide)
  have h1 := Nat.mul_le_mul hTwo hThree
  have h2 := Nat.mul_le_mul h1 hPos
  omega

theorem greenWalkNode_ge {greenSteps stepCount coprimeFactor : Nat}
    (hPos : coprimeFactor > 0) :
    greenWalkNode greenSteps stepCount coprimeFactor ≥ 3 := by
  unfold greenWalkNode
  have hTwo : 2 ^ (1 + 2 * stepCount) ≥ 2 := by
    have : 2 ^ (1 + 2 * stepCount) = 2 * 2 ^ (2 * stepCount) := by rw [Nat.pow_add, Nat.pow_one]
    have : 2 ^ (2 * stepCount) ≥ 1 := Nat.pow_pos (by decide)
    omega
  have hThree : 3 ^ (greenSteps - stepCount) ≥ 1 := Nat.pow_pos (by decide)
  have h1 := Nat.mul_le_mul hTwo hThree
  have h2 := Nat.mul_le_mul h1 hPos
  omega

/-- One green step on \`greenWalkNode\` advances the step count. -/
theorem greenWalkNode_step {greenSteps stepCount coprimeFactor : Nat}
    (hPos : coprimeFactor > 0) (hStep : stepCount < greenSteps) :
    longShootRaw (greenWalkNode greenSteps stepCount coprimeFactor) =
      greenWalkNode greenSteps (stepCount + 1) coprimeFactor := by
  unfold longShootRaw greenWalkNode
  have hExpThree : greenSteps - stepCount = (greenSteps - (stepCount + 1)) + 1 := by omega
  have hPowThree : 3 ^ (greenSteps - stepCount) = 3 ^ (greenSteps - (stepCount + 1)) * 3 := by
    rw [hExpThree]; exact Nat.pow_succ 3 _
  have hPowTwo : 2 ^ (1 + 2 * (stepCount + 1)) = 4 * 2 ^ (1 + 2 * stepCount) := by
    rw [show 1 + 2 * (stepCount + 1) = 2 + (1 + 2 * stepCount) by omega, Nat.pow_add]
  have hProd := greenWalkNode_product_pos (greenSteps := greenSteps) (stepCount := stepCount) hPos
  have hKey : 4 * (2 ^ (1 + 2 * stepCount) * 3 ^ (greenSteps - stepCount) * coprimeFactor) =
      3 * (2 ^ (1 + 2 * (stepCount + 1)) * 3 ^ (greenSteps - (stepCount + 1)) * coprimeFactor) := by
    rw [hPowTwo, hPowThree]
    ac_rfl
  omega

/-- One red step on \`redWalkNode\` advances the step count. -/
theorem redWalkNode_step {redSteps stepCount coprimeFactor : Nat}
    (hPos : coprimeFactor > 0) (hStep : stepCount < redSteps) :
    shortShootRaw (redWalkNode redSteps stepCount coprimeFactor) =
      redWalkNode redSteps (stepCount + 1) coprimeFactor := by
  unfold shortShootRaw redWalkNode
  have hExpThree : redSteps - stepCount = (redSteps - (stepCount + 1)) + 1 := by omega
  have hPowThree : 3 ^ (redSteps - stepCount) = 3 ^ (redSteps - (stepCount + 1)) * 3 := by
    rw [hExpThree]; exact Nat.pow_succ 3 _
  have hPowTwo : 2 ^ (stepCount + 1 + 1) = 2 * 2 ^ (stepCount + 1) := by
    rw [Nat.pow_succ]; ac_rfl
  have hCur := redWalkNode_product_ge (redSteps := redSteps) (stepCount := stepCount) hPos
  have hNext := redWalkNode_product_ge (redSteps := redSteps) (stepCount := stepCount + 1) hPos
  have hKey : 2 * (2 ^ (stepCount + 1) * 3 ^ (redSteps - stepCount) * coprimeFactor) =
      3 * (2 ^ (stepCount + 1 + 1) * 3 ^ (redSteps - (stepCount + 1)) * coprimeFactor) := by
    rw [hPowTwo, hPowThree]
    ac_rfl
  omega

/-- Before the last green step, \`greenWalkNode\` is a long-shoot source. -/
theorem greenWalkNode_longShootSource {greenSteps stepCount coprimeFactor : Nat}
    (hCoprime : coprimeToSix coprimeFactor) (hStep : stepCount < greenSteps) :
    (greenWalkNode greenSteps stepCount coprimeFactor) % 2 = 1 ∧
    (greenWalkNode greenSteps stepCount coprimeFactor) % 3 = 1 ∧
    greenWalkNode greenSteps stepCount coprimeFactor ≥ 5 := by
  obtain ⟨hPos, hOdd, _⟩ := hCoprime
  have hGe := greenWalkNode_ge (greenSteps := greenSteps) (stepCount := stepCount) hPos
  unfold greenWalkNode at *
  have hEvenPow : (2 ^ (1 + 2 * stepCount) * 3 ^ (greenSteps - stepCount) * coprimeFactor) % 2 = 0 := by
    have : 2 ^ (1 + 2 * stepCount) = 2 * 2 ^ (2 * stepCount) := by rw [Nat.pow_add, Nat.pow_one]
    rw [this]
    have : 2 * 2 ^ (2 * stepCount) * 3 ^ (greenSteps - stepCount) * coprimeFactor =
        2 * (2 ^ (2 * stepCount) * 3 ^ (greenSteps - stepCount) * coprimeFactor) := by ac_rfl
    omega
  have hThreeDvd : (2 ^ (1 + 2 * stepCount) * 3 ^ (greenSteps - stepCount) * coprimeFactor) % 3 = 0 := by
    have hExp : greenSteps - stepCount = (greenSteps - stepCount - 1) + 1 := by omega
    have : 3 ^ (greenSteps - stepCount) = 3 ^ (greenSteps - stepCount - 1) * 3 := by
      rw [hExp]; exact Nat.pow_succ 3 _
    rw [this]
    have : 2 ^ (1 + 2 * stepCount) * (3 ^ (greenSteps - stepCount - 1) * 3) * coprimeFactor =
        3 * (2 ^ (1 + 2 * stepCount) * 3 ^ (greenSteps - stepCount - 1) * coprimeFactor) := by ac_rfl
    omega
  -- ≥ 5: product is even and divisible by 3, hence ≥ 6
  have hSix : 2 ^ (1 + 2 * stepCount) * 3 ^ (greenSteps - stepCount) * coprimeFactor ≥ 6 := by
    omega
  omega

/-- Before the last red step, \`redWalkNode\` is a short-shoot source. -/
theorem redWalkNode_shortShootSource {redSteps stepCount coprimeFactor : Nat}
    (hCoprime : coprimeToSix coprimeFactor) (hStep : stepCount < redSteps) :
    (redWalkNode redSteps stepCount coprimeFactor) % 2 = 1 ∧
    (redWalkNode redSteps stepCount coprimeFactor) % 3 = 2 := by
  obtain ⟨hPos, hOdd, _⟩ := hCoprime
  have hGe := redWalkNode_product_ge (redSteps := redSteps) (stepCount := stepCount) hPos
  unfold redWalkNode
  have hEvenPow : (2 ^ (stepCount + 1) * 3 ^ (redSteps - stepCount) * coprimeFactor) % 2 = 0 := by
    have : 2 ^ (stepCount + 1) = 2 * 2 ^ stepCount := by rw [Nat.pow_succ]; ac_rfl
    rw [this]
    have : 2 * 2 ^ stepCount * 3 ^ (redSteps - stepCount) * coprimeFactor =
        2 * (2 ^ stepCount * 3 ^ (redSteps - stepCount) * coprimeFactor) := by ac_rfl
    omega
  have hThreeDvd : (2 ^ (stepCount + 1) * 3 ^ (redSteps - stepCount) * coprimeFactor) % 3 = 0 := by
    have hExp : redSteps - stepCount = (redSteps - stepCount - 1) + 1 := by omega
    have : 3 ^ (redSteps - stepCount) = 3 ^ (redSteps - stepCount - 1) * 3 := by
      rw [hExp]; exact Nat.pow_succ 3 _
    rw [this]
    have : 2 ^ (stepCount + 1) * (3 ^ (redSteps - stepCount - 1) * 3) * coprimeFactor =
        3 * (2 ^ (stepCount + 1) * 3 ^ (redSteps - stepCount - 1) * coprimeFactor) := by ac_rfl
    omega
  omega

/-- The forward walk from a red → green joint follows \`greenWalkNode\`. -/
theorem limbWalk_redToGreenJoint {greenSteps coprimeFactor : Nat}
    (hSteps : greenSteps ≥ 1) (hCoprime : coprimeToSix coprimeFactor) :
    ∀ stepCount, 1 ≤ stepCount → stepCount ≤ greenSteps →
      limbWalk (2 * 3 ^ greenSteps * coprimeFactor + 1) stepCount =
        greenWalkNode greenSteps stepCount coprimeFactor := by
  intro stepCount
  induction stepCount with
  | zero => intro h; omega
  | succ stepCount ih =>
    intro _ hLe
    by_cases hZero : stepCount = 0
    · subst hZero
      -- first step from the joint
      have hJointOdd : (2 * 3 ^ greenSteps * coprimeFactor + 1) % 2 = 1 := by
        have hOddProd : (3 ^ greenSteps * coprimeFactor) % 2 = 1 := by
          rw [Nat.mul_mod, pow_three_odd, hCoprime.2.1]
        have hAssoc : 2 * 3 ^ greenSteps * coprimeFactor = 2 * (3 ^ greenSteps * coprimeFactor) := by ac_rfl
        omega
      have hJointMod : (2 * 3 ^ greenSteps * coprimeFactor + 1) % 3 = 1 := by
        have : 3 ^ greenSteps = 3 ^ (greenSteps - 1) * 3 := by
          rw [show greenSteps = (greenSteps - 1) + 1 by omega]; exact Nat.pow_succ 3 _
        rw [this]
        have : 2 * (3 ^ (greenSteps - 1) * 3) * coprimeFactor =
            3 * (2 * 3 ^ (greenSteps - 1) * coprimeFactor) := by ac_rfl
        omega
      have hJointGe : 2 * 3 ^ greenSteps * coprimeFactor + 1 ≥ 5 := by
        obtain ⟨hPos, _, _⟩ := hCoprime
        have : 3 ^ greenSteps ≥ 3 := by
          have : 3 ^ greenSteps = 3 * 3 ^ (greenSteps - 1) := by
            rw [show greenSteps = (greenSteps - 1) + 1 by omega, Nat.pow_succ]
            rw [show greenSteps - 1 + 1 - 1 = greenSteps - 1 by omega]
            ac_rfl
          have : 3 ^ (greenSteps - 1) ≥ 1 := Nat.pow_pos (by decide)
          omega
        have h1 := Nat.mul_le_mul_left 2 this
        have h2 := Nat.mul_le_mul h1 hPos
        omega
      show (match limbForwardStep (limbWalk (2 * 3 ^ greenSteps * coprimeFactor + 1) 0) with
        | some next => next
        | none => limbWalk (2 * 3 ^ greenSteps * coprimeFactor + 1) 0) = _
      show (match limbForwardStep (2 * 3 ^ greenSteps * coprimeFactor + 1) with
        | some next => next
        | none => 2 * 3 ^ greenSteps * coprimeFactor + 1) = _
      rw [limbForwardStep_eq_some_longShootRaw hJointOdd hJointMod hJointGe]
      -- longShootRaw of the joint equals greenWalkNode 1
      have hPos : coprimeFactor > 0 := hCoprime.1
      have hEq : 2 * 3 ^ greenSteps * coprimeFactor + 1 =
          greenWalkNode greenSteps 0 coprimeFactor := by
        unfold greenWalkNode
        simp
      rw [hEq, greenWalkNode_step hPos (by omega)]
    · have hPrev := ih (by omega) (by omega)
      show (match limbForwardStep (limbWalk (2 * 3 ^ greenSteps * coprimeFactor + 1) stepCount) with
        | some next => next
        | none => limbWalk (2 * 3 ^ greenSteps * coprimeFactor + 1) stepCount) = _
      rw [hPrev]
      obtain ⟨hOdd, hMod, hGe⟩ := greenWalkNode_longShootSource (greenSteps := greenSteps)
        (stepCount := stepCount) hCoprime (by omega)
      rw [limbForwardStep_eq_some_longShootRaw hOdd hMod hGe,
        greenWalkNode_step hCoprime.1 (by omega)]

/-- The forward walk from a green → red joint follows \`redWalkNode\`. -/
theorem limbWalk_greenToRedJoint {redSteps coprimeFactor : Nat}
    (hSteps : redSteps ≥ 1) (hCoprime : coprimeToSix coprimeFactor) :
    ∀ stepCount, 1 ≤ stepCount → stepCount ≤ redSteps →
      limbWalk (2 * 3 ^ redSteps * coprimeFactor - 1) stepCount =
        redWalkNode redSteps stepCount coprimeFactor := by
  intro stepCount
  induction stepCount with
  | zero => intro h; omega
  | succ stepCount ih =>
    intro _ hLe
    have hPos : coprimeFactor > 0 := hCoprime.1
    by_cases hZero : stepCount = 0
    · subst hZero
      have hJointGe := redWalkNode_product_ge (redSteps := redSteps) (stepCount := 0) hPos
      have hJointEq : 2 * 3 ^ redSteps * coprimeFactor - 1 = redWalkNode redSteps 0 coprimeFactor := by
        unfold redWalkNode
        simp
      have hSrc := redWalkNode_shortShootSource (redSteps := redSteps) (stepCount := 0)
        hCoprime (by omega)
      rw [hJointEq] at *
      show (match limbForwardStep (redWalkNode redSteps 0 coprimeFactor) with
        | some next => next
        | none => redWalkNode redSteps 0 coprimeFactor) = _
      rw [limbForwardStep_eq_some_shortShootRaw hSrc.1 hSrc.2,
        redWalkNode_step hPos (by omega)]
    · have hPrev := ih (by omega) (by omega)
      show (match limbForwardStep (limbWalk (2 * 3 ^ redSteps * coprimeFactor - 1) stepCount) with
        | some next => next
        | none => limbWalk (2 * 3 ^ redSteps * coprimeFactor - 1) stepCount) = _
      rw [hPrev]
      obtain ⟨hOdd, hMod⟩ := redWalkNode_shortShootSource (redSteps := redSteps)
        (stepCount := stepCount) hCoprime (by omega)
      rw [limbForwardStep_eq_some_shortShootRaw hOdd hMod, redWalkNode_step hPos (by omega)]


/-! ## Closed joint families -/
/-- Red → green joint whose outgoing green segment ends at a vine. -/
def redToGreenVineJoint (greenSteps index : Nat) : Nat :=
  2 * 3 ^ greenSteps * (6 * index + 1) + 1

/-- Red → green joint whose outgoing green segment ends at a green → red joint. -/
def redToGreenContinuingJoint (greenSteps index : Nat) : Nat :=
  2 * 3 ^ greenSteps * (6 * index + 5) + 1

/-- Coprime factor of a vine-ending green → red joint: \`12 * index + 7\` for odd \`redSteps\`,
\`12 * index + 5\` for even \`redSteps\`. -/
def greenToRedVineFactor (redSteps index : Nat) : Nat :=
  if redSteps % 2 = 1 then 12 * index + 7 else 12 * index + 5

/-- Coprime factor of a continuing green → red joint: \`12 * index + 11\` for odd \`redSteps\`,
\`12 * index + 1\` for even \`redSteps\`. -/
def greenToRedContinuingFactor (redSteps index : Nat) : Nat :=
  if redSteps % 2 = 1 then 12 * index + 11 else 12 * index + 1

/-- Green → red joint whose outgoing red segment ends at a vine. -/
def greenToRedVineJoint (redSteps index : Nat) : Nat :=
  2 * 3 ^ redSteps * greenToRedVineFactor redSteps index - 1

/-- Green → red joint whose outgoing red segment ends at a red → green joint. -/
def greenToRedContinuingJoint (redSteps index : Nat) : Nat :=
  2 * 3 ^ redSteps * greenToRedContinuingFactor redSteps index - 1

/-- Next joint after a continuing red → green joint: \`2 ^ (2 * greenSteps + 1) * (6 * index + 5) + 1\`. -/
def nextJointAfterRedToGreen (greenSteps index : Nat) : Nat :=
  2 ^ (2 * greenSteps + 1) * (6 * index + 5) + 1

/-- Next joint after a continuing green → red joint:
\`2 ^ (redSteps + 1) * greenToRedContinuingFactor redSteps index - 1\`. -/
def nextJointAfterGreenToRed (redSteps index : Nat) : Nat :=
  2 ^ (redSteps + 1) * greenToRedContinuingFactor redSteps index - 1

theorem coprimeToSix_six_mul_add_one (index : Nat) : coprimeToSix (6 * index + 1) := by
  unfold coprimeToSix; omega

theorem coprimeToSix_six_mul_add_five (index : Nat) : coprimeToSix (6 * index + 5) := by
  unfold coprimeToSix; omega

theorem coprimeToSix_twelve_mul_add {index residue : Nat}
    (h : residue = 1 ∨ residue = 5 ∨ residue = 7 ∨ residue = 11) :
    coprimeToSix (12 * index + residue) := by
  unfold coprimeToSix; omega

theorem greenToRedVineFactor_coprime (redSteps index : Nat) :
    coprimeToSix (greenToRedVineFactor redSteps index) := by
  unfold greenToRedVineFactor coprimeToSix
  split <;> omega

theorem greenToRedContinuingFactor_coprime (redSteps index : Nat) :
    coprimeToSix (greenToRedContinuingFactor redSteps index) := by
  unfold greenToRedContinuingFactor coprimeToSix
  split <;> omega

theorem two_mul_pow_three_mul_pos {exponent coprimeFactor : Nat} (hPos : coprimeFactor > 0) :
    2 * 3 ^ exponent * coprimeFactor ≥ 2 := by
  have hThree : 3 ^ exponent ≥ 1 := Nat.pow_pos (by decide)
  have h1 := Nat.mul_le_mul_left 2 hThree
  have h2 := Nat.mul_le_mul h1 hPos
  omega

/-! ### The families consist of joints -/
theorem three_dvd_two_mul_pow_three_mul {greenSteps factor : Nat} (hSteps : greenSteps ≥ 1) :
    2 * 3 ^ greenSteps * factor = 3 * (2 * 3 ^ (greenSteps - 1) * factor) := by
  have : 3 ^ greenSteps = 3 * 3 ^ (greenSteps - 1) := by
    rw [show greenSteps = (greenSteps - 1) + 1 by omega, Nat.pow_succ]
    rw [show greenSteps - 1 + 1 - 1 = greenSteps - 1 by omega]
    ac_rfl
  rw [this]
  ac_rfl

theorem redToGreenVineJoint_isJoint {greenSteps : Nat} (hSteps : greenSteps ≥ 1) (index : Nat) :
    isRedToGreenJoint (redToGreenVineJoint greenSteps index) := by
  unfold isRedToGreenJoint redToGreenVineJoint
  have hThree := three_dvd_two_mul_pow_three_mul (greenSteps := greenSteps) (factor := 6 * index + 1) hSteps
  have hOddPow : (3 ^ greenSteps * (6 * index + 1)) % 2 = 1 := by
    rw [Nat.mul_mod, pow_three_odd]
    omega
  have hAssoc : 2 * 3 ^ greenSteps * (6 * index + 1) = 2 * (3 ^ greenSteps * (6 * index + 1)) := by
    ac_rfl
  omega

theorem redToGreenContinuingJoint_isJoint {greenSteps : Nat} (hSteps : greenSteps ≥ 1) (index : Nat) :
    isRedToGreenJoint (redToGreenContinuingJoint greenSteps index) := by
  unfold isRedToGreenJoint redToGreenContinuingJoint
  have hThree := three_dvd_two_mul_pow_three_mul (greenSteps := greenSteps) (factor := 6 * index + 5) hSteps
  have hOddPow : (3 ^ greenSteps * (6 * index + 5)) % 2 = 1 := by
    rw [Nat.mul_mod, pow_three_odd]
    omega
  have hAssoc : 2 * 3 ^ greenSteps * (6 * index + 5) = 2 * (3 ^ greenSteps * (6 * index + 5)) := by
    ac_rfl
  omega

theorem greenToRed_product_mod_twentyfour {redSteps factor : Nat} (hSteps : redSteps ≥ 1)
    (hFactor : (redSteps % 2 = 1 ∧ (factor % 12 = 7 ∨ factor % 12 = 11)) ∨
      (redSteps % 2 = 0 ∧ (factor % 12 = 5 ∨ factor % 12 = 1))) :
    (2 * 3 ^ redSteps * factor) % 24 = 18 := by
  rcases hFactor with ⟨hOdd, hRes⟩ | ⟨hEven, hRes⟩
  · have hPow := (pow_three_mod_twelve redSteps).1 hOdd
    have hSplit : 3 ^ redSteps = 12 * (3 ^ redSteps / 12) + 3 := by omega
    have hDouble : 2 * 3 ^ redSteps = 24 * (3 ^ redSteps / 12) + 6 := by omega
    have hFactorSplit : factor = 12 * (factor / 12) + factor % 12 := by omega
    have hProduct : 2 * 3 ^ redSteps * factor =
        24 * ((3 ^ redSteps / 12) * factor) + 6 * factor := by
      calc 2 * 3 ^ redSteps * factor
          = (24 * (3 ^ redSteps / 12) + 6) * factor := by rw [← hDouble]
        _ = 24 * ((3 ^ redSteps / 12) * factor) + 6 * factor := by
          rw [Nat.add_mul, Nat.mul_assoc]
    rcases hRes with h7 | h11
    · rw [h7] at hFactorSplit
      omega
    · rw [h11] at hFactorSplit
      omega
  · have hPow := (pow_three_mod_twelve redSteps).2 hEven (by omega)
    have hSplit : 3 ^ redSteps = 12 * (3 ^ redSteps / 12) + 9 := by omega
    have hDouble : 2 * 3 ^ redSteps = 24 * (3 ^ redSteps / 12) + 18 := by omega
    have hFactorSplit : factor = 12 * (factor / 12) + factor % 12 := by omega
    have hProduct : 2 * 3 ^ redSteps * factor =
        24 * ((3 ^ redSteps / 12) * factor) + 18 * factor := by
      calc 2 * 3 ^ redSteps * factor
          = (24 * (3 ^ redSteps / 12) + 18) * factor := by rw [← hDouble]
        _ = 24 * ((3 ^ redSteps / 12) * factor) + 18 * factor := by
          rw [Nat.add_mul, Nat.mul_assoc]
    have hOddFactor : factor = 2 * (factor / 2) + 1 := by omega
    rcases hRes with h5 | h1
    · rw [h5] at hFactorSplit
      omega
    · rw [h1] at hFactorSplit
      omega

theorem greenToRedVineJoint_isJoint {redSteps : Nat} (hSteps : redSteps ≥ 1) (index : Nat) :
    isGreenToRedJoint (greenToRedVineJoint redSteps index) := by
  have hMod : (2 * 3 ^ redSteps * greenToRedVineFactor redSteps index) % 24 = 18 := by
    apply greenToRed_product_mod_twentyfour hSteps
    unfold greenToRedVineFactor
    by_cases hOdd : redSteps % 2 = 1
    · left; simp [hOdd]
    · right; simp [hOdd]; omega
  have hPos := two_mul_pow_three_mul_pos (exponent := redSteps)
    (greenToRedVineFactor_coprime redSteps index).1
  unfold isGreenToRedJoint greenToRedVineJoint
  omega

theorem greenToRedContinuingJoint_isJoint {redSteps : Nat} (hSteps : redSteps ≥ 1) (index : Nat) :
    isGreenToRedJoint (greenToRedContinuingJoint redSteps index) := by
  have hMod : (2 * 3 ^ redSteps * greenToRedContinuingFactor redSteps index) % 24 = 18 := by
    apply greenToRed_product_mod_twentyfour hSteps
    unfold greenToRedContinuingFactor
    by_cases hOdd : redSteps % 2 = 1
    · left; simp [hOdd]
    · right; simp [hOdd]; omega
  have hPos := two_mul_pow_three_mul_pos (exponent := redSteps)
    (greenToRedContinuingFactor_coprime redSteps index).1
  unfold isGreenToRedJoint greenToRedContinuingJoint
  omega


/-! ### End nodes of the outgoing segments -/
/-- After `greenSteps` green steps from `2 * 3 ^ greenSteps * coprimeFactor + 1` the node is
`2 ^ (2 * greenSteps + 1) * coprimeFactor + 1`. -/
theorem greenWalkNode_end (greenSteps coprimeFactor : Nat) :
    greenWalkNode greenSteps greenSteps coprimeFactor =
      2 ^ (2 * greenSteps + 1) * coprimeFactor + 1 := by
  unfold greenWalkNode
  rw [Nat.sub_self, Nat.pow_zero, Nat.mul_one, show 1 + 2 * greenSteps = 2 * greenSteps + 1 by omega]

/-- After `redSteps` red steps from `2 * 3 ^ redSteps * coprimeFactor - 1` the node is
`2 ^ (redSteps + 1) * coprimeFactor - 1`. -/
theorem redWalkNode_end (redSteps coprimeFactor : Nat) :
    redWalkNode redSteps redSteps coprimeFactor = 2 ^ (redSteps + 1) * coprimeFactor - 1 := by
  unfold redWalkNode
  rw [Nat.sub_self, Nat.pow_zero, Nat.mul_one]

theorem greenEnd_mod_three {greenSteps coprimeFactor : Nat} (hSteps : greenSteps ≥ 1) :
    (2 ^ (2 * greenSteps + 1) * coprimeFactor + 1) % 3 = (2 * (coprimeFactor % 3) + 1) % 3 := by
  have hPow : 2 ^ (2 * greenSteps + 1) % 3 = 2 :=
    (pow_two_mod_three (2 * greenSteps + 1)).2 (by omega)
  rw [Nat.add_mod, Nat.mul_mod, hPow]
  have _ := hSteps
  omega

theorem redEnd_mod_three (redSteps coprimeFactor : Nat) :
    (2 ^ (redSteps + 1) * coprimeFactor) % 3 =
      (2 ^ (redSteps + 1) % 3 * (coprimeFactor % 3)) % 3 :=
  Nat.mul_mod _ _ _

/-- Vine-ending red → green joints: after `greenSteps` green steps the limb is at a vine. -/
theorem redToGreenVineJoint_lands_on_vine {greenSteps : Nat} (hSteps : greenSteps ≥ 1) (index : Nat) :
    isVine (limbWalk (redToGreenVineJoint greenSteps index) greenSteps) := by
  have hWalk := limbWalk_redToGreenJoint hSteps (coprimeToSix_six_mul_add_one index)
    greenSteps hSteps (Nat.le_refl _)
  unfold redToGreenVineJoint at *
  rw [hWalk, greenWalkNode_end]
  have hMod := greenEnd_mod_three (greenSteps := greenSteps) (coprimeFactor := 6 * index + 1) hSteps
  have hFactorMod : (6 * index + 1) % 3 = 1 := by omega
  rw [hFactorMod] at hMod
  unfold isVine
  have hEven : (2 ^ (2 * greenSteps + 1) * (6 * index + 1)) % 2 = 0 := by
    rw [show 2 * greenSteps + 1 = (2 * greenSteps) + 1 by omega, Nat.pow_succ]
    have hAssoc : 2 ^ (2 * greenSteps) * 2 * (6 * index + 1) = 2 * (2 ^ (2 * greenSteps) * (6 * index + 1)) := by ac_rfl
    omega
  have hGoalMod : (2 ^ (2 * greenSteps + 1) * (6 * index + 1) + 1) % 3 = 0 := by omega
  have hOddEnd : (2 ^ (2 * greenSteps + 1) * (6 * index + 1) + 1) % 2 = 1 := by omega
  exact ⟨hOddEnd, hGoalMod⟩

/-- For `greenSteps ≥ 1`, `2 ^ (2 * greenSteps + 1) ≡ 8 (mod 24)`. -/
theorem pow_two_odd_exponent_mod_twentyfour {greenSteps : Nat} (hSteps : greenSteps ≥ 1) :
    2 ^ (2 * greenSteps + 1) % 24 = 8 := by
  induction greenSteps with
  | zero => omega
  | succ greenSteps ih =>
    by_cases hZero : greenSteps = 0
    · subst hZero; decide
    · have hPrev := ih (by omega)
      have hSplit : 2 ^ (2 * (greenSteps + 1) + 1) = 4 * 2 ^ (2 * greenSteps + 1) := by
        rw [show 2 * (greenSteps + 1) + 1 = (2 * greenSteps + 1) + 2 by omega, Nat.pow_add]
        ac_rfl
      have hForm : 2 ^ (2 * greenSteps + 1) = 24 * (2 ^ (2 * greenSteps + 1) / 24) + 8 := by omega
      omega

/-- Continuing red → green joints: after `greenSteps` green steps the limb is at the next joint
`2 ^ (2 * greenSteps + 1) * (6 * index + 5) + 1`, a green → red joint and not a vine. -/
theorem redToGreenContinuingJoint_lands_on_next_joint {greenSteps : Nat} (hSteps : greenSteps ≥ 1)
    (index : Nat) :
    limbWalk (redToGreenContinuingJoint greenSteps index) greenSteps =
        nextJointAfterRedToGreen greenSteps index ∧
      isGreenToRedJoint (nextJointAfterRedToGreen greenSteps index) ∧
      ¬ isVine (nextJointAfterRedToGreen greenSteps index) := by
  have hWalk := limbWalk_redToGreenJoint hSteps (coprimeToSix_six_mul_add_five index)
    greenSteps hSteps (Nat.le_refl _)
  unfold redToGreenContinuingJoint at hWalk
  rw [greenWalkNode_end] at hWalk
  refine ⟨hWalk, ?_, ?_⟩
  · unfold isGreenToRedJoint nextJointAfterRedToGreen
    have hPow := pow_two_odd_exponent_mod_twentyfour hSteps
    have hForm : 2 ^ (2 * greenSteps + 1) = 24 * (2 ^ (2 * greenSteps + 1) / 24) + 8 := by omega
    have hFactor : 6 * index + 5 = 6 * index + 5 := rfl
    have hProd : 2 ^ (2 * greenSteps + 1) * (6 * index + 5) =
        24 * ((2 ^ (2 * greenSteps + 1) / 24) * (6 * index + 5)) + 8 * (6 * index + 5) := by
      calc 2 ^ (2 * greenSteps + 1) * (6 * index + 5)
          = (24 * (2 ^ (2 * greenSteps + 1) / 24) + 8) * (6 * index + 5) := by rw [← hForm]
        _ = 24 * ((2 ^ (2 * greenSteps + 1) / 24) * (6 * index + 5)) + 8 * (6 * index + 5) := by
          rw [Nat.add_mul, Nat.mul_assoc]
    have _ := hFactor
    omega
  · unfold isVine nextJointAfterRedToGreen
    have hMod := greenEnd_mod_three (greenSteps := greenSteps) (coprimeFactor := 6 * index + 5) hSteps
    omega


/-! ### Green → red joints: outgoing red segment -/

theorem redEnd_ge_two {redSteps coprimeFactor : Nat} (hPos : coprimeFactor > 0) :
    2 ^ (redSteps + 1) * coprimeFactor ≥ 2 := by
  have hTwo : 2 ^ (redSteps + 1) ≥ 2 := by
    rw [Nat.pow_succ]
    have : 2 ^ redSteps ≥ 1 := Nat.pow_pos (by decide)
    omega
  have := Nat.mul_le_mul hTwo hPos
  omega

/-- The end `2 ^ (redSteps + 1) * coprimeFactor - 1` of the outgoing red segment is a vine exactly
when the parity-dependent residue condition on `coprimeFactor` holds. -/
theorem redEnd_isVine_iff {redSteps coprimeFactor : Nat} (hCoprime : coprimeToSix coprimeFactor) :
    isVine (2 ^ (redSteps + 1) * coprimeFactor - 1) ↔
      ((redSteps % 2 = 1 ∧ coprimeFactor % 3 = 1) ∨ (redSteps % 2 = 0 ∧ coprimeFactor % 3 = 2)) := by
  obtain ⟨hPos, _, hNotThree⟩ := hCoprime
  have hGe := redEnd_ge_two (redSteps := redSteps) hPos
  have hEven : (2 ^ (redSteps + 1) * coprimeFactor) % 2 = 0 := by
    rw [Nat.pow_succ]
    have hAssoc : 2 ^ redSteps * 2 * coprimeFactor = 2 * (2 ^ redSteps * coprimeFactor) := by ac_rfl
    omega
  have hMod := redEnd_mod_three redSteps coprimeFactor
  have hTwoMod := pow_two_mod_three (redSteps + 1)
  unfold isVine
  constructor
  · intro hVine
    have hPlus : (2 ^ (redSteps + 1) * coprimeFactor) % 3 = 1 := by omega
    rw [hMod] at hPlus
    by_cases hOdd : redSteps % 2 = 1
    · have hP := hTwoMod.1 (by omega)
      rw [hP] at hPlus
      left; omega
    · have hP := hTwoMod.2 (by omega)
      rw [hP] at hPlus
      right; omega
  · intro hCase
    rcases hCase with ⟨hOdd, h1⟩ | ⟨hEvenSteps, h2⟩
    · have hP := hTwoMod.1 (by omega)
      have : (2 ^ (redSteps + 1) * coprimeFactor) % 3 = 1 := by rw [hMod, hP, h1]
      omega
    · have hP := hTwoMod.2 (by omega)
      have : (2 ^ (redSteps + 1) * coprimeFactor) % 3 = 1 := by rw [hMod, hP, h2]
      omega

/-- Vine-ending green → red joints: after `redSteps` red steps the limb is at a vine. -/
theorem greenToRedVineJoint_lands_on_vine {redSteps : Nat} (hSteps : redSteps ≥ 1) (index : Nat) :
    isVine (limbWalk (greenToRedVineJoint redSteps index) redSteps) := by
  have hCoprime := greenToRedVineFactor_coprime redSteps index
  have hWalk := limbWalk_greenToRedJoint hSteps hCoprime redSteps hSteps (Nat.le_refl _)
  unfold greenToRedVineJoint at *
  rw [hWalk, redWalkNode_end]
  rw [redEnd_isVine_iff hCoprime]
  unfold greenToRedVineFactor
  by_cases hOdd : redSteps % 2 = 1
  · rw [ite_eq_left hOdd]
    left; exact ⟨hOdd, by omega⟩
  · rw [ite_eq_right hOdd]
    right; exact ⟨by omega, by omega⟩

/-- Continuing green → red joints: after `redSteps` red steps the limb is at the next joint
`2 ^ (redSteps + 1) * greenToRedContinuingFactor redSteps index - 1`, a red → green joint and not a vine. -/
theorem greenToRedContinuingJoint_lands_on_next_joint {redSteps : Nat} (hSteps : redSteps ≥ 1)
    (index : Nat) :
    limbWalk (greenToRedContinuingJoint redSteps index) redSteps =
        nextJointAfterGreenToRed redSteps index ∧
      isRedToGreenJoint (nextJointAfterGreenToRed redSteps index) ∧
      ¬ isVine (nextJointAfterGreenToRed redSteps index) := by
  have hCoprime := greenToRedContinuingFactor_coprime redSteps index
  have hWalk := limbWalk_greenToRedJoint hSteps hCoprime redSteps hSteps (Nat.le_refl _)
  unfold greenToRedContinuingJoint at hWalk
  rw [redWalkNode_end] at hWalk
  refine ⟨hWalk, ?_, ?_⟩
  · have hNotVine : ¬ isVine (nextJointAfterGreenToRed redSteps index) := by
      intro hVine
      unfold nextJointAfterGreenToRed at hVine
      rw [redEnd_isVine_iff hCoprime] at hVine
      unfold greenToRedContinuingFactor at hVine
      by_cases hOdd : redSteps % 2 = 1
      · rw [ite_eq_left hOdd] at hVine; omega
      · rw [ite_eq_right hOdd] at hVine; omega
    have hGe := redEnd_ge_two (redSteps := redSteps) hCoprime.1
    have hFour : (2 ^ (redSteps + 1) * greenToRedContinuingFactor redSteps index) % 4 = 0 := by
      have hPow : 2 ^ (redSteps + 1) = 4 * 2 ^ (redSteps - 1) := by
        rw [show redSteps + 1 = 2 + (redSteps - 1) by omega, Nat.pow_add]
      rw [hPow]
      have hAssoc : 4 * 2 ^ (redSteps - 1) * greenToRedContinuingFactor redSteps index =
          4 * (2 ^ (redSteps - 1) * greenToRedContinuingFactor redSteps index) := by ac_rfl
      omega
    have hModThree : (2 ^ (redSteps + 1) * greenToRedContinuingFactor redSteps index - 1) % 3 = 1 := by
      have hMod := redEnd_mod_three redSteps (greenToRedContinuingFactor redSteps index)
      have hTwoMod := pow_two_mod_three (redSteps + 1)
      have hGe := hGe
      unfold greenToRedContinuingFactor
      by_cases hOdd : redSteps % 2 = 1
      · rw [ite_eq_left hOdd]
        have hP := hTwoMod.1 (by omega)
        unfold greenToRedContinuingFactor at hMod
        rw [ite_eq_left hOdd] at hMod
        have : (2 ^ (redSteps + 1) * (12 * index + 11)) % 3 = 2 := by rw [hMod, hP]; omega
        omega
      · rw [ite_eq_right hOdd]
        have hP := hTwoMod.2 (by omega)
        unfold greenToRedContinuingFactor at hMod
        rw [ite_eq_right hOdd] at hMod
        have : (2 ^ (redSteps + 1) * (12 * index + 1)) % 3 = 2 := by rw [hMod, hP]; omega
        omega
    have hModFour : (2 ^ (redSteps + 1) * greenToRedContinuingFactor redSteps index - 1) % 4 = 3 := by omega
    unfold isRedToGreenJoint nextJointAfterGreenToRed
    omega
  · intro hVine
    unfold nextJointAfterGreenToRed at hVine
    rw [redEnd_isVine_iff hCoprime] at hVine
    unfold greenToRedContinuingFactor at hVine
    by_cases hOdd : redSteps % 2 = 1
    · simp [hOdd] at hVine; omega
    · simp [hOdd] at hVine; omega


/-! ### Segment lengths read from a joint -/

/-- Coprime factor of the outgoing green segment at a red → green joint. -/
def redToGreenOutgoingFactor (joint : Nat) : Nat :=
  (joint - 1) / (2 * 3 ^ threeAdicVal (joint - 1))

/-- Coprime factor of the outgoing red segment at a green → red joint. -/
def greenToRedOutgoingFactor (joint : Nat) : Nat :=
  (joint + 1) / (2 * 3 ^ threeAdicVal (joint + 1))

/-- A red → green joint has `joint - 1 = 2 * 3 ^ greenSteps * coprimeFactor` with
`greenSteps ≥ 1` and `coprimeFactor` coprime to 6. -/
theorem redToGreenJoint_minus_one_factorization {joint : Nat} (hJoint : isRedToGreenJoint joint) :
    threeAdicVal (joint - 1) ≥ 1 ∧
    joint - 1 = 2 * 3 ^ threeAdicVal (joint - 1) * redToGreenOutgoingFactor joint ∧
    coprimeToSix (redToGreenOutgoingFactor joint) := by
  unfold isRedToGreenJoint at hJoint
  have hHalf : (joint - 1) / 2 = 3 * (2 * (joint / 12) + 1) := by omega
  have hEqTwo : joint - 1 = 2 * ((joint - 1) / 2) := by omega
  have hOddHalf : ((joint - 1) / 2) % 2 = 1 := by omega
  have hHalfPos : (joint - 1) / 2 > 0 := by omega
  have hValThree : threeAdicVal (joint - 1) = threeAdicVal ((joint - 1) / 2) := by
    conv => lhs; rw [hEqTwo]
    exact threeAdicVal_coprime_mul (by decide : 2 % 3 ≠ 0) _
  have hSplitThree := threeAdicVal_split (value := (joint - 1) / 2) hHalfPos
  have hGe : threeAdicVal ((joint - 1) / 2) ≥ 1 := by
    rw [hHalf, threeAdicVal_three_mul (by omega)]
    omega
  have hFactorEq : redToGreenOutgoingFactor joint =
      ((joint - 1) / 2) / 3 ^ threeAdicVal ((joint - 1) / 2) := by
    unfold redToGreenOutgoingFactor
    rw [hValThree, ← Nat.div_div_eq_div_mul]
  refine ⟨by omega, ?_, ?_⟩
  · rw [hFactorEq]
    calc joint - 1 = 2 * ((joint - 1) / 2) := hEqTwo
      _ = 2 * (3 ^ threeAdicVal ((joint - 1) / 2) *
            (((joint - 1) / 2) / 3 ^ threeAdicVal ((joint - 1) / 2))) := by rw [← hSplitThree.1]
      _ = 2 * 3 ^ threeAdicVal (joint - 1) *
            (((joint - 1) / 2) / 3 ^ threeAdicVal ((joint - 1) / 2)) := by
          rw [hValThree]; ac_rfl
  · rw [hFactorEq]
    unfold coprimeToSix
    refine ⟨?_, ?_, hSplitThree.2⟩
    · rcases Nat.eq_zero_or_pos (((joint - 1) / 2) / 3 ^ threeAdicVal ((joint - 1) / 2)) with h0 | h
      · exfalso
        have := hSplitThree.1
        rw [h0, Nat.mul_zero] at this
        omega
      · exact h
    · -- the quotient is odd because (joint - 1) / 2 is odd
      by_cases hOdd : (((joint - 1) / 2) / 3 ^ threeAdicVal ((joint - 1) / 2)) % 2 = 1
      · exact hOdd
      · exfalso
        have hEven : (((joint - 1) / 2) / 3 ^ threeAdicVal ((joint - 1) / 2)) % 2 = 0 := by omega
        have hProdOdd : (3 ^ threeAdicVal ((joint - 1) / 2) *
            (((joint - 1) / 2) / 3 ^ threeAdicVal ((joint - 1) / 2))) % 2 = 0 := by
          rw [Nat.mul_mod, hEven]
          simp
        rw [← hSplitThree.1] at hProdOdd
        omega


/-- A green → red joint has `joint + 1 = 2 * 3 ^ redSteps * coprimeFactor` with
`redSteps ≥ 1` and `coprimeFactor` coprime to 6. -/
theorem greenToRedJoint_plus_one_factorization {joint : Nat} (hJoint : isGreenToRedJoint joint) :
    threeAdicVal (joint + 1) ≥ 1 ∧
    joint + 1 = 2 * 3 ^ threeAdicVal (joint + 1) * greenToRedOutgoingFactor joint ∧
    coprimeToSix (greenToRedOutgoingFactor joint) := by
  unfold isGreenToRedJoint at hJoint
  have hHalf : (joint + 1) / 2 = 3 * (4 * (joint / 24) + 3) := by omega
  have hEqTwo : joint + 1 = 2 * ((joint + 1) / 2) := by omega
  have hOddHalf : ((joint + 1) / 2) % 2 = 1 := by omega
  have hHalfPos : (joint + 1) / 2 > 0 := by omega
  have hValThree : threeAdicVal (joint + 1) = threeAdicVal ((joint + 1) / 2) := by
    conv => lhs; rw [hEqTwo]
    exact threeAdicVal_coprime_mul (by decide : 2 % 3 ≠ 0) _
  have hSplitThree := threeAdicVal_split (value := (joint + 1) / 2) hHalfPos
  have hGe : threeAdicVal ((joint + 1) / 2) ≥ 1 := by
    rw [hHalf, threeAdicVal_three_mul (by omega)]
    omega
  have hFactorEq : greenToRedOutgoingFactor joint =
      ((joint + 1) / 2) / 3 ^ threeAdicVal ((joint + 1) / 2) := by
    unfold greenToRedOutgoingFactor
    rw [hValThree, ← Nat.div_div_eq_div_mul]
  refine ⟨by omega, ?_, ?_⟩
  · rw [hFactorEq]
    calc joint + 1 = 2 * ((joint + 1) / 2) := hEqTwo
      _ = 2 * (3 ^ threeAdicVal ((joint + 1) / 2) *
            (((joint + 1) / 2) / 3 ^ threeAdicVal ((joint + 1) / 2))) := by rw [← hSplitThree.1]
      _ = 2 * 3 ^ threeAdicVal (joint + 1) *
            (((joint + 1) / 2) / 3 ^ threeAdicVal ((joint + 1) / 2)) := by
          rw [hValThree]; ac_rfl
  · rw [hFactorEq]
    unfold coprimeToSix
    refine ⟨?_, ?_, hSplitThree.2⟩
    · rcases Nat.eq_zero_or_pos (((joint + 1) / 2) / 3 ^ threeAdicVal ((joint + 1) / 2)) with h0 | h
      · exfalso
        have := hSplitThree.1
        rw [h0, Nat.mul_zero] at this
        omega
      · exact h
    · by_cases hOdd : (((joint + 1) / 2) / 3 ^ threeAdicVal ((joint + 1) / 2)) % 2 = 1
      · exact hOdd
      · exfalso
        have hEven : (((joint + 1) / 2) / 3 ^ threeAdicVal ((joint + 1) / 2)) % 2 = 0 := by omega
        have hProdOdd : (3 ^ threeAdicVal ((joint + 1) / 2) *
            (((joint + 1) / 2) / 3 ^ threeAdicVal ((joint + 1) / 2))) % 2 = 0 := by
          rw [Nat.mul_mod, hEven]
          simp
        rw [← hSplitThree.1] at hProdOdd
        omega


/-- Outgoing green segment length at a red → green joint, read from the joint alone. -/
theorem redToGreenJoint_outgoing_green_steps {joint : Nat} (hJoint : isRedToGreenJoint joint) :
    limbWalk joint (threeAdicVal (joint - 1)) =
      2 ^ (2 * threeAdicVal (joint - 1) + 1) * redToGreenOutgoingFactor joint + 1 := by
  obtain ⟨hGe, hFact, hCoprime⟩ := redToGreenJoint_minus_one_factorization hJoint
  have hJointEq : joint = 2 * 3 ^ threeAdicVal (joint - 1) * redToGreenOutgoingFactor joint + 1 := by
    have : joint ≥ 1 := by unfold isRedToGreenJoint at hJoint; omega
    omega
  have hWalk := limbWalk_redToGreenJoint hGe hCoprime (threeAdicVal (joint - 1)) hGe (Nat.le_refl _)
  rw [greenWalkNode_end] at hWalk
  rw [← hWalk, ← hJointEq]

/-- Outgoing red segment length at a green → red joint, read from the joint alone. -/
theorem greenToRedJoint_outgoing_red_steps {joint : Nat} (hJoint : isGreenToRedJoint joint) :
    limbWalk joint (threeAdicVal (joint + 1)) =
      2 ^ (threeAdicVal (joint + 1) + 1) * greenToRedOutgoingFactor joint - 1 := by
  obtain ⟨hGe, hFact, hCoprime⟩ := greenToRedJoint_plus_one_factorization hJoint
  have hPos := two_mul_pow_three_mul_pos (exponent := threeAdicVal (joint + 1)) hCoprime.1
  have hJointEq : joint = 2 * 3 ^ threeAdicVal (joint + 1) * greenToRedOutgoingFactor joint - 1 := by
    omega
  have hWalk := limbWalk_greenToRedJoint hGe hCoprime (threeAdicVal (joint + 1)) hGe (Nat.le_refl _)
  rw [redWalkNode_end] at hWalk
  rw [← hWalk, ← hJointEq]

/-- Vine rule at a red → green joint: the outgoing green segment ends at a vine exactly when the
outgoing coprime factor is `1 mod 6`. -/
theorem redToGreenJoint_outgoing_vine_iff {joint : Nat} (hJoint : isRedToGreenJoint joint) :
    isVine (limbWalk joint (threeAdicVal (joint - 1))) ↔ redToGreenOutgoingFactor joint % 6 = 1 := by
  obtain ⟨hGe, _, hCoprime⟩ := redToGreenJoint_minus_one_factorization hJoint
  rw [redToGreenJoint_outgoing_green_steps hJoint]
  have hMod := greenEnd_mod_three (greenSteps := threeAdicVal (joint - 1))
    (coprimeFactor := redToGreenOutgoingFactor joint) hGe
  have hEven : (2 ^ (2 * threeAdicVal (joint - 1) + 1) * redToGreenOutgoingFactor joint) % 2 = 0 := by
    rw [show 2 * threeAdicVal (joint - 1) + 1 = (2 * threeAdicVal (joint - 1)) + 1 by omega, Nat.pow_succ]
    have hAssoc : 2 ^ (2 * threeAdicVal (joint - 1)) * 2 * redToGreenOutgoingFactor joint =
        2 * (2 ^ (2 * threeAdicVal (joint - 1)) * redToGreenOutgoingFactor joint) := by ac_rfl
    omega
  have hSix := (coprimeToSix_iff_mod_six (redToGreenOutgoingFactor joint)).1 hCoprime
  unfold isVine
  constructor
  · intro hVine
    have : (2 ^ (2 * threeAdicVal (joint - 1) + 1) * redToGreenOutgoingFactor joint + 1) % 3 = 0 := hVine.2
    omega
  · intro hOne
    have hOddEnd : (2 ^ (2 * threeAdicVal (joint - 1) + 1) * redToGreenOutgoingFactor joint + 1) % 2 = 1 := by
      omega
    exact ⟨hOddEnd, by omega⟩

/-- Vine rule at a green → red joint: the outgoing red segment ends at a vine exactly when the
outgoing coprime factor is `1 mod 3` for odd `redSteps` and `2 mod 3` for even `redSteps`. -/
theorem greenToRedJoint_outgoing_vine_iff {joint : Nat} (hJoint : isGreenToRedJoint joint) :
    isVine (limbWalk joint (threeAdicVal (joint + 1))) ↔
      ((threeAdicVal (joint + 1) % 2 = 1 ∧ greenToRedOutgoingFactor joint % 3 = 1) ∨
        (threeAdicVal (joint + 1) % 2 = 0 ∧ greenToRedOutgoingFactor joint % 3 = 2)) := by
  obtain ⟨hGe, hFact, hCoprime⟩ := greenToRedJoint_plus_one_factorization hJoint
  rw [greenToRedJoint_outgoing_red_steps hJoint]
  exact redEnd_isVine_iff hCoprime


/-! ### Incoming segment lengths read from a joint -/

/-- Incoming red segment at a red → green joint: the joint is the last node of the red segment
with length `twoAdicVal (joint + 1) - 1`. -/
theorem redToGreenJoint_incoming_red_steps {joint : Nat} (hJoint : isRedToGreenJoint joint) :
    twoAdicVal (joint + 1) ≥ 2 ∧
    redRunLengthOf joint = twoAdicVal (joint + 1) - 1 ∧
    ∃ coprimeFactor, coprimeToSix coprimeFactor ∧
      redRunNode (twoAdicVal (joint + 1) - 1) (twoAdicVal (joint + 1) - 2) coprimeFactor = joint := by
  have hMod : joint % 12 = 7 := hJoint
  have hShort : isShortShoot joint := ((isRedToGreenJoint_iff joint).1 hJoint).1
  obtain ⟨runLength, stepIndex, coprimeFactor, hLength, hStep, hCoprime, hNode⟩ :=
    redRunNode_exists_of_isShortShoot hShort
  obtain ⟨hTwo, hThree, _⟩ := redRunNode_coordinates hLength hStep hCoprime
  rw [hNode] at hTwo hThree
  -- `joint + 1` is not divisible by 3, so the joint is the end of its red segment
  have hNotThree : (joint + 1) % 3 ≠ 0 := by omega
  have hAdd := redRunNode_add_one (runLength := runLength) (stepIndex := stepIndex) hCoprime.1
  rw [hNode] at hAdd
  have hLast : runLength - 1 - stepIndex = 0 := by
    by_cases hZero : runLength - 1 - stepIndex = 0
    · exact hZero
    · exfalso
      apply hNotThree
      rw [hAdd]
      have hPow : 3 ^ (runLength - 1 - stepIndex) =
          3 * 3 ^ (runLength - 1 - stepIndex - 1) := by
        rw [show runLength - 1 - stepIndex = (runLength - 1 - stepIndex - 1) + 1 by omega, Nat.pow_succ]
        rw [show runLength - 1 - stepIndex - 1 + 1 - 1 = runLength - 1 - stepIndex - 1 by omega]
        ac_rfl
      rw [hPow]
      have : 2 ^ (stepIndex + 2) * (3 * 3 ^ (runLength - 1 - stepIndex - 1)) * coprimeFactor =
          3 * (2 ^ (stepIndex + 2) * 3 ^ (runLength - 1 - stepIndex - 1) * coprimeFactor) := by ac_rfl
      omega
  have hEndIndex : stepIndex = runLength - 1 := by omega
  have hLen : runLength = twoAdicVal (joint + 1) - 1 := by omega
  have hRecovered : redRunLengthOf joint = runLength := by
    have := redRunNode_coordinates_unique hShort hLength hStep hCoprime hNode
    omega
  refine ⟨by omega, by omega, coprimeFactor, hCoprime, ?_⟩
  rw [← hLen, show twoAdicVal (joint + 1) - 2 = runLength - 1 by omega, ← hEndIndex]
  exact hNode

/-- Odd part of `joint - 1` at a green → red joint, coprime to 6. -/
def greenToRedIncomingFactor (joint : Nat) : Nat :=
  (joint - 1) / 2 ^ twoAdicVal (joint - 1)

theorem greenToRedJoint_minus_one_factorization {joint : Nat} (hJoint : isGreenToRedJoint joint) :
    twoAdicVal (joint - 1) ≥ 3 ∧
    joint - 1 = 2 ^ twoAdicVal (joint - 1) * greenToRedIncomingFactor joint ∧
    coprimeToSix (greenToRedIncomingFactor joint) := by
  have hMod : joint % 24 = 17 := hJoint
  have hLong : isLongShoot joint := ((isGreenToRedJoint_iff joint).1 hJoint).1
  obtain ⟨hFact, hTwoGe, hCoprime⟩ := longShoot_factorization (show joint > 1 by omega) hLong
  have hNotThree : (joint - 1) % 3 ≠ 0 := by omega
  obtain ⟨hSplit, hOdd⟩ := twoAdicVal_split (value := joint - 1) (by omega)
  have hNotDvdThree : greenToRedIncomingFactor joint % 3 ≠ 0 := by
    unfold greenToRedIncomingFactor
    intro hDvd
    apply hNotThree
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hDvd
    have : 3 ∣ joint - 1 := by
      refine ⟨2 ^ twoAdicVal (joint - 1) * q, ?_⟩
      calc joint - 1 = 2 ^ twoAdicVal (joint - 1) * ((joint - 1) / 2 ^ twoAdicVal (joint - 1)) := hSplit
        _ = 2 ^ twoAdicVal (joint - 1) * (3 * q) := by rw [hq]
        _ = 3 * (2 ^ twoAdicVal (joint - 1) * q) := by ac_rfl
    omega
  refine ⟨hTwoGe, hSplit, ?_⟩
  unfold greenToRedIncomingFactor coprimeToSix
  refine ⟨?_, hOdd, hNotDvdThree⟩
  rcases Nat.eq_zero_or_pos ((joint - 1) / 2 ^ twoAdicVal (joint - 1)) with h0 | h
  · exfalso; rw [h0, Nat.mul_zero] at hSplit; omega
  · exact h

/-- Incoming green segment length at a green → red joint, floor-free parity split:
`(twoPower - 2) / 2` for even `twoPower`, `(twoPower - 1) / 2` for odd `twoPower`. -/
def incomingGreenSteps (joint : Nat) : Nat :=
  if twoAdicVal (joint - 1) % 2 = 0 then (twoAdicVal (joint - 1) - 2) / 2
  else (twoAdicVal (joint - 1) - 1) / 2

/-- Incoming green segment at a green → red joint: the joint is the last node of the green segment
whose length is `incomingGreenSteps joint`. Even `twoAdicVal (joint - 1)` means that segment started
from a blue seed (base power 4); odd means it started from a red → green joint (base power 3). -/
theorem greenToRedJoint_incoming_green_steps {joint : Nat} (hJoint : isGreenToRedJoint joint) :
    twoAdicVal (joint - 1) ≥ 3 ∧
    incomingGreenSteps joint ≥ 1 ∧
    (twoAdicVal (joint - 1) % 2 = 0 →
      incomingGreenSteps joint = (twoAdicVal (joint - 1) - 2) / 2 ∧
      greenRunNode 4 (incomingGreenSteps joint) (incomingGreenSteps joint - 1)
        (greenToRedIncomingFactor joint) = joint ∧
      isSeed (longShootParentRaw (greenRunStart 4 (incomingGreenSteps joint)
        (greenToRedIncomingFactor joint)))) ∧
    (twoAdicVal (joint - 1) % 2 = 1 →
      incomingGreenSteps joint = (twoAdicVal (joint - 1) - 1) / 2 ∧
      greenRunNode 3 (incomingGreenSteps joint) (incomingGreenSteps joint - 1)
        (greenToRedIncomingFactor joint) = joint ∧
      isRedToGreenJoint (longShootParentRaw (greenRunStart 3 (incomingGreenSteps joint)
        (greenToRedIncomingFactor joint)))) := by
  obtain ⟨hTwoGe, hSplit, hCoprime⟩ := greenToRedJoint_minus_one_factorization hJoint
  refine ⟨hTwoGe, ?_, ?_, ?_⟩
  · unfold incomingGreenSteps
    split <;> omega
  · intro hEven
    have hLen : incomingGreenSteps joint = (twoAdicVal (joint - 1) - 2) / 2 := by
      unfold incomingGreenSteps; rw [ite_eq_left hEven]
    have hExp : 4 + 2 * (incomingGreenSteps joint - 1) = twoAdicVal (joint - 1) := by omega
    have hNode : greenRunNode 4 (incomingGreenSteps joint) (incomingGreenSteps joint - 1)
        (greenToRedIncomingFactor joint) = joint := by
      have hSub := greenRunNode_sub_one 4 (incomingGreenSteps joint) (incomingGreenSteps joint - 1)
        (greenToRedIncomingFactor joint)
      rw [Nat.sub_self, Nat.pow_zero,
        Nat.mul_one, hExp] at hSub
      have hJointPos : joint ≥ 1 := by have : joint % 24 = 17 := hJoint; omega
      unfold greenRunNode at hSub ⊢
      omega
    exact ⟨hLen, hNode, greenRunStart_incoming_seed hCoprime⟩
  · intro hOddExp
    have hLen : incomingGreenSteps joint = (twoAdicVal (joint - 1) - 1) / 2 := by
      unfold incomingGreenSteps; rw [ite_eq_right (by omega)]
    have hExp : 3 + 2 * (incomingGreenSteps joint - 1) = twoAdicVal (joint - 1) := by omega
    have hNode : greenRunNode 3 (incomingGreenSteps joint) (incomingGreenSteps joint - 1)
        (greenToRedIncomingFactor joint) = joint := by
      have hSub := greenRunNode_sub_one 3 (incomingGreenSteps joint) (incomingGreenSteps joint - 1)
        (greenToRedIncomingFactor joint)
      rw [Nat.sub_self, Nat.pow_zero,
        Nat.mul_one, hExp] at hSub
      have hJointPos : joint ≥ 1 := by have : joint % 24 = 17 := hJoint; omega
      unfold greenRunNode at hSub ⊢
      omega
    refine ⟨hLen, hNode, ?_⟩
    -- parent of the green start with base power 3 is `2 * 3 ^ length * factor + 1`, a red → green joint
    have hLenPos : incomingGreenSteps joint ≥ 1 := by omega
    have hParent : longShootParentRaw (greenRunStart 3 (incomingGreenSteps joint)
        (greenToRedIncomingFactor joint)) =
        2 * 3 ^ incomingGreenSteps joint * greenToRedIncomingFactor joint + 1 := by
      unfold longShootParentRaw greenRunStart
      have hPow : 3 ^ incomingGreenSteps joint = 3 * 3 ^ (incomingGreenSteps joint - 1) := by
        rw [show incomingGreenSteps joint = (incomingGreenSteps joint - 1) + 1 by omega, Nat.pow_succ]
        rw [show incomingGreenSteps joint - 1 + 1 - 1 = incomingGreenSteps joint - 1 by omega]
        ac_rfl
      have hEight : 2 ^ 3 * 3 ^ (incomingGreenSteps joint - 1) * greenToRedIncomingFactor joint =
          8 * (3 ^ (incomingGreenSteps joint - 1) * greenToRedIncomingFactor joint) := by ac_rfl
      rw [hEight]
      rw [hPow]
      have hSix : 2 * (3 * 3 ^ (incomingGreenSteps joint - 1)) * greenToRedIncomingFactor joint =
          6 * (3 ^ (incomingGreenSteps joint - 1) * greenToRedIncomingFactor joint) := by
        rw [show (6 : Nat) = 2 * 3 from rfl]; ac_rfl
      omega
    rw [hParent]
    have hIsJoint := redToGreenContinuingJoint_isJoint (greenSteps := incomingGreenSteps joint) hLenPos 0
    -- reuse the residue argument directly
    unfold isRedToGreenJoint
    have hThree := three_dvd_two_mul_pow_three_mul (greenSteps := incomingGreenSteps joint)
      (factor := greenToRedIncomingFactor joint) hLenPos
    have hOddProd : (3 ^ incomingGreenSteps joint * greenToRedIncomingFactor joint) % 2 = 1 := by
      rw [Nat.mul_mod, pow_three_odd, hCoprime.2.1]
    have hAssoc : 2 * 3 ^ incomingGreenSteps joint * greenToRedIncomingFactor joint =
        2 * (3 ^ incomingGreenSteps joint * greenToRedIncomingFactor joint) := by ac_rfl
    omega


/-! ### Completeness and disjointness of the vine / continuing families -/

/-- Every red → green joint is a vine-ending joint or a continuing joint, according to its
outgoing coprime factor modulo 6. -/
theorem redToGreenJoint_vine_or_continuing {joint : Nat} (hJoint : isRedToGreenJoint joint) :
    (∃ index, joint = redToGreenVineJoint (threeAdicVal (joint - 1)) index) ∨
    (∃ index, joint = redToGreenContinuingJoint (threeAdicVal (joint - 1)) index) := by
  obtain ⟨hGe, hFact, hCoprime⟩ := redToGreenJoint_minus_one_factorization hJoint
  have hSix := (coprimeToSix_iff_mod_six (redToGreenOutgoingFactor joint)).1 hCoprime
  have hJointPos : joint ≥ 1 := by have : joint % 12 = 7 := hJoint; omega
  rcases hSix.2 with hOne | hFive
  · left
    refine ⟨redToGreenOutgoingFactor joint / 6, ?_⟩
    unfold redToGreenVineJoint
    have hFactor : redToGreenOutgoingFactor joint = 6 * (redToGreenOutgoingFactor joint / 6) + 1 := by omega
    have hProd : 2 * 3 ^ threeAdicVal (joint - 1) * redToGreenOutgoingFactor joint =
        2 * 3 ^ threeAdicVal (joint - 1) * (6 * (redToGreenOutgoingFactor joint / 6) + 1) := by rw [← hFactor]
    omega
  · right
    refine ⟨redToGreenOutgoingFactor joint / 6, ?_⟩
    unfold redToGreenContinuingJoint
    have hFactor : redToGreenOutgoingFactor joint = 6 * (redToGreenOutgoingFactor joint / 6) + 5 := by omega
    have hProd : 2 * 3 ^ threeAdicVal (joint - 1) * redToGreenOutgoingFactor joint =
        2 * 3 ^ threeAdicVal (joint - 1) * (6 * (redToGreenOutgoingFactor joint / 6) + 5) := by rw [← hFactor]
    omega

/-- Reading back the outgoing data of a vine-ending red → green joint. -/
theorem redToGreenVineJoint_outgoing_factor {greenSteps : Nat} (_hSteps : greenSteps ≥ 1) (index : Nat) :
    threeAdicVal (redToGreenVineJoint greenSteps index - 1) = greenSteps ∧
    redToGreenOutgoingFactor (redToGreenVineJoint greenSteps index) = 6 * index + 1 := by
  have hSub : redToGreenVineJoint greenSteps index - 1 = 2 * 3 ^ greenSteps * (6 * index + 1) := by
    unfold redToGreenVineJoint; omega
  have hVal : threeAdicVal (redToGreenVineJoint greenSteps index - 1) = greenSteps := by
    rw [hSub]
    exact threeAdicVal_two_mul_pow_three_mul (coprimeToSix_six_mul_add_one index)
  refine ⟨hVal, ?_⟩
  unfold redToGreenOutgoingFactor
  rw [hVal, hSub]
  have hPos : 2 * 3 ^ greenSteps > 0 := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  exact Nat.mul_div_cancel_left _ hPos

/-- Reading back the outgoing data of a continuing red → green joint. -/
theorem redToGreenContinuingJoint_outgoing_factor {greenSteps : Nat} (_hSteps : greenSteps ≥ 1) (index : Nat) :
    threeAdicVal (redToGreenContinuingJoint greenSteps index - 1) = greenSteps ∧
    redToGreenOutgoingFactor (redToGreenContinuingJoint greenSteps index) = 6 * index + 5 := by
  have hSub : redToGreenContinuingJoint greenSteps index - 1 = 2 * 3 ^ greenSteps * (6 * index + 5) := by
    unfold redToGreenContinuingJoint; omega
  have hVal : threeAdicVal (redToGreenContinuingJoint greenSteps index - 1) = greenSteps := by
    rw [hSub]
    exact threeAdicVal_two_mul_pow_three_mul (coprimeToSix_six_mul_add_five index)
  refine ⟨hVal, ?_⟩
  unfold redToGreenOutgoingFactor
  rw [hVal, hSub]
  have hPos : 2 * 3 ^ greenSteps > 0 := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  exact Nat.mul_div_cancel_left _ hPos

/-- The two red → green families are disjoint. -/
theorem redToGreenJoint_families_disjoint {greenSteps : Nat} (hSteps : greenSteps ≥ 1)
    (index : Nat) {greenSteps' : Nat} (hSteps' : greenSteps' ≥ 1) (index' : Nat) :
    redToGreenVineJoint greenSteps index ≠ redToGreenContinuingJoint greenSteps' index' := by
  intro hEq
  obtain ⟨_, hLeft⟩ := redToGreenVineJoint_outgoing_factor hSteps index
  obtain ⟨_, hRight⟩ := redToGreenContinuingJoint_outgoing_factor hSteps' index'
  rw [hEq] at hLeft
  omega

/-- Parameters of each red → green family are unique. -/
theorem redToGreenVineJoint_injective {greenSteps : Nat} (hSteps : greenSteps ≥ 1) (index : Nat)
    {greenSteps' : Nat} (hSteps' : greenSteps' ≥ 1) (index' : Nat)
    (hEq : redToGreenVineJoint greenSteps index = redToGreenVineJoint greenSteps' index') :
    greenSteps = greenSteps' ∧ index = index' := by
  obtain ⟨hVal, hFac⟩ := redToGreenVineJoint_outgoing_factor hSteps index
  obtain ⟨hVal', hFac'⟩ := redToGreenVineJoint_outgoing_factor hSteps' index'
  rw [hEq] at hVal hFac
  omega

theorem redToGreenContinuingJoint_injective {greenSteps : Nat} (hSteps : greenSteps ≥ 1) (index : Nat)
    {greenSteps' : Nat} (hSteps' : greenSteps' ≥ 1) (index' : Nat)
    (hEq : redToGreenContinuingJoint greenSteps index = redToGreenContinuingJoint greenSteps' index') :
    greenSteps = greenSteps' ∧ index = index' := by
  obtain ⟨hVal, hFac⟩ := redToGreenContinuingJoint_outgoing_factor hSteps index
  obtain ⟨hVal', hFac'⟩ := redToGreenContinuingJoint_outgoing_factor hSteps' index'
  rw [hEq] at hVal hFac
  omega


/-! ### Green → red families: completeness, disjointness, uniqueness -/

/-- The residue of the outgoing coprime factor of a green → red joint, by parity of `redSteps`. -/
theorem greenToRedJoint_outgoing_factor_residue {joint : Nat} (hJoint : isGreenToRedJoint joint) :
    (threeAdicVal (joint + 1) % 2 = 1 ∧
      (greenToRedOutgoingFactor joint % 12 = 7 ∨ greenToRedOutgoingFactor joint % 12 = 11)) ∨
    (threeAdicVal (joint + 1) % 2 = 0 ∧
      (greenToRedOutgoingFactor joint % 12 = 5 ∨ greenToRedOutgoingFactor joint % 12 = 1)) := by
  obtain ⟨hGe, hFact, hCoprime⟩ := greenToRedJoint_plus_one_factorization hJoint
  have hMod : joint % 24 = 17 := hJoint
  have hProd : (2 * 3 ^ threeAdicVal (joint + 1) * greenToRedOutgoingFactor joint) % 24 = 18 := by omega
  have hSix := (coprimeToSix_iff_mod_six (greenToRedOutgoingFactor joint)).1 hCoprime
  -- reduce to the factor modulo 12
  have hFactorSplit : greenToRedOutgoingFactor joint =
      12 * (greenToRedOutgoingFactor joint / 12) + greenToRedOutgoingFactor joint % 12 := by omega
  by_cases hOdd : threeAdicVal (joint + 1) % 2 = 1
  · left
    refine ⟨hOdd, ?_⟩
    have hPow := (pow_three_mod_twelve _).1 hOdd
    have hDouble : 2 * 3 ^ threeAdicVal (joint + 1) =
        24 * (3 ^ threeAdicVal (joint + 1) / 12) + 6 := by omega
    have hProduct : 2 * 3 ^ threeAdicVal (joint + 1) * greenToRedOutgoingFactor joint =
        24 * ((3 ^ threeAdicVal (joint + 1) / 12) * greenToRedOutgoingFactor joint) +
          6 * greenToRedOutgoingFactor joint := by
      calc 2 * 3 ^ threeAdicVal (joint + 1) * greenToRedOutgoingFactor joint
          = (24 * (3 ^ threeAdicVal (joint + 1) / 12) + 6) * greenToRedOutgoingFactor joint := by
            rw [← hDouble]
        _ = 24 * ((3 ^ threeAdicVal (joint + 1) / 12) * greenToRedOutgoingFactor joint) +
          6 * greenToRedOutgoingFactor joint := by rw [Nat.add_mul, Nat.mul_assoc]
    omega
  · right
    have hEven : threeAdicVal (joint + 1) % 2 = 0 := by omega
    refine ⟨hEven, ?_⟩
    have hPow := (pow_three_mod_twelve _).2 hEven (by omega)
    have hDouble : 2 * 3 ^ threeAdicVal (joint + 1) =
        24 * (3 ^ threeAdicVal (joint + 1) / 12) + 18 := by omega
    have hProduct : 2 * 3 ^ threeAdicVal (joint + 1) * greenToRedOutgoingFactor joint =
        24 * ((3 ^ threeAdicVal (joint + 1) / 12) * greenToRedOutgoingFactor joint) +
          18 * greenToRedOutgoingFactor joint := by
      calc 2 * 3 ^ threeAdicVal (joint + 1) * greenToRedOutgoingFactor joint
          = (24 * (3 ^ threeAdicVal (joint + 1) / 12) + 18) * greenToRedOutgoingFactor joint := by
            rw [← hDouble]
        _ = 24 * ((3 ^ threeAdicVal (joint + 1) / 12) * greenToRedOutgoingFactor joint) +
          18 * greenToRedOutgoingFactor joint := by rw [Nat.add_mul, Nat.mul_assoc]
    omega

/-- Every green → red joint is a vine-ending joint or a continuing joint. -/
theorem greenToRedJoint_vine_or_continuing {joint : Nat} (hJoint : isGreenToRedJoint joint) :
    (∃ index, joint = greenToRedVineJoint (threeAdicVal (joint + 1)) index) ∨
    (∃ index, joint = greenToRedContinuingJoint (threeAdicVal (joint + 1)) index) := by
  obtain ⟨hGe, hFact, hCoprime⟩ := greenToRedJoint_plus_one_factorization hJoint
  have hRes := greenToRedJoint_outgoing_factor_residue hJoint
  rcases hRes with ⟨hOdd, hCases⟩ | ⟨hEven, hCases⟩
  · rcases hCases with h7 | h11
    · left
      refine ⟨greenToRedOutgoingFactor joint / 12, ?_⟩
      unfold greenToRedVineJoint greenToRedVineFactor
      rw [ite_eq_left hOdd]
      have hFactor : greenToRedOutgoingFactor joint = 12 * (greenToRedOutgoingFactor joint / 12) + 7 := by omega
      have hProd : 2 * 3 ^ threeAdicVal (joint + 1) * greenToRedOutgoingFactor joint =
          2 * 3 ^ threeAdicVal (joint + 1) * (12 * (greenToRedOutgoingFactor joint / 12) + 7) := by
        rw [← hFactor]
      omega
    · right
      refine ⟨greenToRedOutgoingFactor joint / 12, ?_⟩
      unfold greenToRedContinuingJoint greenToRedContinuingFactor
      rw [ite_eq_left hOdd]
      have hFactor : greenToRedOutgoingFactor joint = 12 * (greenToRedOutgoingFactor joint / 12) + 11 := by omega
      have hProd : 2 * 3 ^ threeAdicVal (joint + 1) * greenToRedOutgoingFactor joint =
          2 * 3 ^ threeAdicVal (joint + 1) * (12 * (greenToRedOutgoingFactor joint / 12) + 11) := by
        rw [← hFactor]
      omega
  · rcases hCases with h5 | h1
    · left
      refine ⟨greenToRedOutgoingFactor joint / 12, ?_⟩
      unfold greenToRedVineJoint greenToRedVineFactor
      rw [ite_eq_right (by omega)]
      have hFactor : greenToRedOutgoingFactor joint = 12 * (greenToRedOutgoingFactor joint / 12) + 5 := by omega
      have hProd : 2 * 3 ^ threeAdicVal (joint + 1) * greenToRedOutgoingFactor joint =
          2 * 3 ^ threeAdicVal (joint + 1) * (12 * (greenToRedOutgoingFactor joint / 12) + 5) := by
        rw [← hFactor]
      omega
    · right
      refine ⟨greenToRedOutgoingFactor joint / 12, ?_⟩
      unfold greenToRedContinuingJoint greenToRedContinuingFactor
      rw [ite_eq_right (by omega)]
      have hFactor : greenToRedOutgoingFactor joint = 12 * (greenToRedOutgoingFactor joint / 12) + 1 := by omega
      have hProd : 2 * 3 ^ threeAdicVal (joint + 1) * greenToRedOutgoingFactor joint =
          2 * 3 ^ threeAdicVal (joint + 1) * (12 * (greenToRedOutgoingFactor joint / 12) + 1) := by
        rw [← hFactor]
      omega

theorem greenToRedVineJoint_outgoing_factor {redSteps : Nat} (_hSteps : redSteps ≥ 1) (index : Nat) :
    threeAdicVal (greenToRedVineJoint redSteps index + 1) = redSteps ∧
    greenToRedOutgoingFactor (greenToRedVineJoint redSteps index) = greenToRedVineFactor redSteps index := by
  have hPos := two_mul_pow_three_mul_pos (exponent := redSteps) (greenToRedVineFactor_coprime redSteps index).1
  have hAdd : greenToRedVineJoint redSteps index + 1 =
      2 * 3 ^ redSteps * greenToRedVineFactor redSteps index := by
    unfold greenToRedVineJoint; omega
  have hVal : threeAdicVal (greenToRedVineJoint redSteps index + 1) = redSteps := by
    rw [hAdd]
    exact threeAdicVal_two_mul_pow_three_mul (greenToRedVineFactor_coprime redSteps index)
  refine ⟨hVal, ?_⟩
  unfold greenToRedOutgoingFactor
  rw [hVal, hAdd]
  exact Nat.mul_div_cancel_left _ (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))

theorem greenToRedContinuingJoint_outgoing_factor {redSteps : Nat} (_hSteps : redSteps ≥ 1) (index : Nat) :
    threeAdicVal (greenToRedContinuingJoint redSteps index + 1) = redSteps ∧
    greenToRedOutgoingFactor (greenToRedContinuingJoint redSteps index) =
      greenToRedContinuingFactor redSteps index := by
  have hPos := two_mul_pow_three_mul_pos (exponent := redSteps) (greenToRedContinuingFactor_coprime redSteps index).1
  have hAdd : greenToRedContinuingJoint redSteps index + 1 =
      2 * 3 ^ redSteps * greenToRedContinuingFactor redSteps index := by
    unfold greenToRedContinuingJoint; omega
  have hVal : threeAdicVal (greenToRedContinuingJoint redSteps index + 1) = redSteps := by
    rw [hAdd]
    exact threeAdicVal_two_mul_pow_three_mul (greenToRedContinuingFactor_coprime redSteps index)
  refine ⟨hVal, ?_⟩
  unfold greenToRedOutgoingFactor
  rw [hVal, hAdd]
  exact Nat.mul_div_cancel_left _ (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))

/-- The two green → red families are disjoint. -/
theorem greenToRedJoint_families_disjoint {redSteps : Nat} (hSteps : redSteps ≥ 1)
    (index : Nat) {redSteps' : Nat} (hSteps' : redSteps' ≥ 1) (index' : Nat) :
    greenToRedVineJoint redSteps index ≠ greenToRedContinuingJoint redSteps' index' := by
  intro hEq
  obtain ⟨hVal, hFac⟩ := greenToRedVineJoint_outgoing_factor hSteps index
  obtain ⟨hVal', hFac'⟩ := greenToRedContinuingJoint_outgoing_factor hSteps' index'
  rw [hEq] at hVal hFac
  have hStepsEq : redSteps = redSteps' := by omega
  subst hStepsEq
  unfold greenToRedVineFactor at hFac
  unfold greenToRedContinuingFactor at hFac'
  by_cases hOdd : redSteps % 2 = 1
  · rw [ite_eq_left hOdd] at hFac hFac'; omega
  · rw [ite_eq_right hOdd] at hFac hFac'; omega

theorem greenToRedVineJoint_injective {redSteps : Nat} (hSteps : redSteps ≥ 1) (index : Nat)
    {redSteps' : Nat} (hSteps' : redSteps' ≥ 1) (index' : Nat)
    (hEq : greenToRedVineJoint redSteps index = greenToRedVineJoint redSteps' index') :
    redSteps = redSteps' ∧ index = index' := by
  obtain ⟨hVal, hFac⟩ := greenToRedVineJoint_outgoing_factor hSteps index
  obtain ⟨hVal', hFac'⟩ := greenToRedVineJoint_outgoing_factor hSteps' index'
  rw [hEq] at hVal hFac
  have hStepsEq : redSteps = redSteps' := by omega
  subst hStepsEq
  unfold greenToRedVineFactor at hFac hFac'
  refine ⟨rfl, ?_⟩
  split at hFac <;> split at hFac' <;> omega

theorem greenToRedContinuingJoint_injective {redSteps : Nat} (hSteps : redSteps ≥ 1) (index : Nat)
    {redSteps' : Nat} (hSteps' : redSteps' ≥ 1) (index' : Nat)
    (hEq : greenToRedContinuingJoint redSteps index = greenToRedContinuingJoint redSteps' index') :
    redSteps = redSteps' ∧ index = index' := by
  obtain ⟨hVal, hFac⟩ := greenToRedContinuingJoint_outgoing_factor hSteps index
  obtain ⟨hVal', hFac'⟩ := greenToRedContinuingJoint_outgoing_factor hSteps' index'
  rw [hEq] at hVal hFac
  have hStepsEq : redSteps = redSteps' := by omega
  subst hStepsEq
  unfold greenToRedContinuingFactor at hFac hFac'
  refine ⟨rfl, ?_⟩
  split at hFac <;> split at hFac' <;> omega

end LeanStructural
