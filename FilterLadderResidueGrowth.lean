import JointsAndVines

/-!
# Filter Ladder Residue Growth: Layers 0–4, Coprime 2-Adic Row Preservation, and Tower Exclusion

Pure \`Nat\` formalization in Goldie's botanical naming, scoped to the single-limb
**infinite-segment limb** (every red segment of length 1, every green segment of length 1 or 2).

## What is formalized
1. **Layers 0–4 of the concrete filter ladder.**
   - Layer 0: red-segment starts \`3 + 8 * index\`, whose parent \`5 + 12 * index\` is never red.
   - Layer 1 (mod 24): \`3 + 24 * index\` dies at a red vine, \`11 + 24 * index\` continues the red
     segment to length at least 2, \`19 + 24 * index\` is a length-1 red segment ending at a
     red → green joint.
   - Layer 2 (mod 48): \`19 + 48 * index\` is an entry opener (blue-seed parent),
     \`43 + 48 * index\` is an interior length-1 red node (green → red joint parent).
   - Layer 3: every \`43 + 48 * index\` is itself a red → green joint, so it never dies on the red
     side; the continuing-coprime subfamily hands off to a green → red joint, the vine-ending
     subfamily dies on the green side at a green vine. The one-green-step continuing branch is
     \`139 + 144 * index\`, the two-green-step continuing branch is \`91 + 432 * index\`.
   - Layer 4: requiring the next red node to land back in \`43 + 48 * index\` lifts strictly to
     \`427 + 432 * index\` (one green step) and \`523 + 1296 * index\` (two green steps).
2. **Coprime 2-adic row preservation.** For every odd multiplier, every offset and every target
   valuation, \`multiplier * index + offset\` attains that exact 2-adic valuation for infinitely
   many indices (the sampled row is the 2-adic ruler shifted by a 2-adic amount).
3. **Nested filter towers.** A \`FilterTower\` records nested residue classes. If a layer rejects
   the zero lift, the surviving residue grows by at least the previous modulus. Every finite
   prefix has infinitely many positive solutions. If the zero lift is rejected infinitely often,
   the residues are unbounded, so no natural number satisfies all layers at once.

## Honest scope boundary
This module formalizes the complete filter-ladder architecture: Layers 0–4, coprime 2-adic ruler
preservation, and the exact finite-non-empty / infinite-empty exclusion theorem for any tower
that rejects the zero lift infinitely often. Closing the concrete aperiodic
\`{one green step, two green steps, length-1 red}\` infinite-segment limb unconditionally reduces
to one remaining obligation: proving that no infinite aperiodic word in \`{1, 2}\` can keep the
zero lift (\`residue (layer + 1) = residue layer\`) at every layer from some layer onward.
That obligation is **not** proved here, and it is not assumed as an axiom.
-/

namespace LeanStructural

/-! ## Part 1 — Concrete filter ladder, Layers 0–4 -/

/-- Layer 0: every red-segment start \`3 + 8 * index\` is a red node. -/
theorem layerZero_redStart_isRedNode (index : Nat) : isRedNode (3 + 8 * index) := by
  unfold isRedNode
  omega

/-- Layer 0: the short-shoot parent of the red-segment start \`3 + 8 * index\` is \`5 + 12 * index\`. -/
theorem layerZero_redStart_parent (index : Nat) :
    shortShootParentRaw (3 + 8 * index) = 5 + 12 * index := by
  unfold shortShootParentRaw
  omega

/-- Layer 0: the parent \`5 + 12 * index\` is never red; it is a blue seed or a green → red joint. -/
theorem layerZero_parent_not_red_seed_or_greenToRedJoint (index : Nat) :
    ¬ isRedNode (5 + 12 * index) ∧
      (isSeed (5 + 12 * index) ∨ isGreenToRedJoint (5 + 12 * index)) := by
  unfold isRedNode isSeed isGreenToRedJoint
  omega

/-- Layer 1: the mod-24 split of the red-segment starts \`3 + 8 * index\`. -/
theorem layerOne_modTwentyFour_split (index : Nat) :
    (3 + 8 * index) % 24 = 3 ∨ (3 + 8 * index) % 24 = 11 ∨ (3 + 8 * index) % 24 = 19 := by
  omega

/-- Layer 1: \`3 + 24 * index\` is a red vine, so the limb dies at once on the red side. -/
theorem layerOne_three_mod_twentyFour_isRedVine (index : Nat) :
    isRedNode (3 + 24 * index) ∧ isVine (3 + 24 * index) := by
  unfold isRedNode isVine
  omega

/-- Layer 1: \`11 + 24 * index\` takes a short shoot to \`7 + 16 * index\`, which is again red,
so its red segment has length at least 2. -/
theorem layerOne_eleven_mod_twentyFour_redContinues (index : Nat) :
    isShortShootSource (11 + 24 * index) ∧
      shortShootRaw (11 + 24 * index) = 7 + 16 * index ∧
      isRedNode (shortShootRaw (11 + 24 * index)) := by
  unfold isShortShootSource shortShootRaw isRedNode
  omega

/-- Layer 1: \`19 + 24 * index\` is a red → green joint, i.e. a length-1 red segment that hands
off to a green segment. -/
theorem layerOne_nineteen_mod_twentyFour_isRedToGreenJoint (index : Nat) :
    isRedNode (19 + 24 * index) ∧ isRedToGreenJoint (19 + 24 * index) := by
  unfold isRedNode isRedToGreenJoint
  omega

/-- Layer 2: the mod-48 split of \`19 + 24 * index\`. -/
theorem layerTwo_modFortyEight_split (index : Nat) :
    (19 + 24 * index) % 48 = 19 ∨ (19 + 24 * index) % 48 = 43 := by
  omega

/-- Layer 2: \`19 + 48 * index\` has the blue-seed parent \`29 + 72 * index\` (entry opener). -/
theorem layerTwo_nineteen_mod_fortyEight_seedParent (index : Nat) :
    shortShootParentRaw (19 + 48 * index) = 29 + 72 * index ∧
      isSeed (shortShootParentRaw (19 + 48 * index)) := by
  unfold shortShootParentRaw isSeed
  omega

/-- Layer 2: \`43 + 48 * index\` has the green → red joint parent \`65 + 72 * index\`
(interior length-1 red node). -/
theorem layerTwo_fortyThree_mod_fortyEight_greenToRedJointParent (index : Nat) :
    shortShootParentRaw (43 + 48 * index) = 65 + 72 * index ∧
      isGreenToRedJoint (shortShootParentRaw (43 + 48 * index)) := by
  unfold shortShootParentRaw isGreenToRedJoint
  omega

/-- Layer 3: every interior length-1 red node \`43 + 48 * index\` is itself a red → green joint,
and is not a vine, so it never dies on the red side. -/
theorem layerThree_fortyThree_mod_fortyEight_isRedToGreenJoint (index : Nat) :
    isRedToGreenJoint (43 + 48 * index) ∧ ¬ isVine (43 + 48 * index) := by
  unfold isRedToGreenJoint isVine
  omega

/-- Layer 3: the first green node after \`43 + 48 * index\` is \`57 + 64 * index\`. -/
theorem layerThree_firstGreen_formula (index : Nat) :
    longShootRaw (43 + 48 * index) = 57 + 64 * index := by
  unfold longShootRaw
  omega

/-- Layer 3: each interior node \`43 + 48 * index\` is a vine-ending or a continuing
red → green joint, decided by its outgoing coprime factor modulo 6. -/
theorem layerThree_vineEnding_or_continuing (index : Nat) :
    (∃ vineIndex, 43 + 48 * index =
        redToGreenVineJoint (threeAdicVal (43 + 48 * index - 1)) vineIndex) ∨
    (∃ continuingIndex, 43 + 48 * index =
        redToGreenContinuingJoint (threeAdicVal (43 + 48 * index - 1)) continuingIndex) :=
  redToGreenJoint_vine_or_continuing (layerThree_fortyThree_mod_fortyEight_isRedToGreenJoint index).1

/-- Layer 3: the vine-ending subfamily (coprime factor \`1 mod 6\`) dies on the **green side**,
at the end of its outgoing green segment. -/
theorem layerThree_vineEnding_dies_on_green_side {index : Nat}
    (hVineEnding : redToGreenOutgoingFactor (43 + 48 * index) % 6 = 1) :
    isVine (limbWalk (43 + 48 * index) (threeAdicVal (43 + 48 * index - 1))) :=
  (redToGreenJoint_outgoing_vine_iff
    (layerThree_fortyThree_mod_fortyEight_isRedToGreenJoint index).1).2 hVineEnding

/-- Layer 3: the continuing-coprime subfamily (coprime factor \`5 mod 6\`) does not end at a vine;
its outgoing green segment hands off to a green → red joint. -/
theorem layerThree_continuing_survives_green_side {index : Nat}
    (hContinuing : redToGreenOutgoingFactor (43 + 48 * index) % 6 = 5) :
    ¬ isVine (limbWalk (43 + 48 * index) (threeAdicVal (43 + 48 * index - 1))) := by
  intro hVine
  have hOne := (redToGreenJoint_outgoing_vine_iff
    (layerThree_fortyThree_mod_fortyEight_isRedToGreenJoint index).1).1 hVine
  omega

/-- Layer 3 example: \`43\` is a vine-ending joint (\`43 - 1 = 2 * 3 * 7\`, coprime factor \`7\`). -/
theorem layerThree_fortyThree_vineEnding :
    threeAdicVal (43 - 1) = 1 ∧ redToGreenOutgoingFactor 43 = 7 ∧
      43 = redToGreenVineJoint 1 1 := by
  have hVal : threeAdicVal (43 - 1) = 1 := by
    rw [show (43 : Nat) - 1 = 2 * 3 ^ 1 * 7 by decide]
    exact threeAdicVal_two_mul_pow_three_mul (by unfold coprimeToSix; decide)
  refine ⟨hVal, ?_, by decide⟩
  unfold redToGreenOutgoingFactor
  rw [hVal]

/-- Layer 3 example: \`43\` dies on the green side at the green vine \`57\`. -/
theorem layerThree_fortyThree_dies_at_greenVine_fiftySeven :
    limbWalk 43 1 = 57 ∧ isGreenNode 57 ∧ isVine 57 := by
  refine ⟨?_, by unfold isGreenNode; decide, by unfold isVine; decide⟩
  have hWalk := limbWalk_redToGreenJoint (greenSteps := 1) (coprimeFactor := 7) (by omega)
    (by unfold coprimeToSix; decide) 1 (by omega) (Nat.le_refl _)
  rw [show (43 : Nat) = 2 * 3 ^ 1 * 7 + 1 by decide, hWalk]
  decide

/-- Layer 3 example: \`91\` is a continuing joint (\`91 - 1 = 2 * 3 ^ 2 * 5\`, coprime factor \`5\`). -/
theorem layerThree_ninetyOne_continuing :
    threeAdicVal (91 - 1) = 2 ∧ redToGreenOutgoingFactor 91 = 5 ∧
      91 = redToGreenContinuingJoint 2 0 := by
  have hVal : threeAdicVal (91 - 1) = 2 := by
    rw [show (91 : Nat) - 1 = 2 * 3 ^ 2 * 5 by decide]
    exact threeAdicVal_two_mul_pow_three_mul (by unfold coprimeToSix; decide)
  refine ⟨hVal, ?_, by decide⟩
  unfold redToGreenOutgoingFactor
  rw [hVal]

/-- Layer 3 example: \`91\` walks two green steps \`91 → 121 → 161\` to the green → red joint \`161\`. -/
theorem layerThree_ninetyOne_walks_to_greenToRedJoint_oneSixtyOne :
    limbWalk 91 1 = 121 ∧ limbWalk 91 2 = 161 ∧ isGreenToRedJoint 161 := by
  have hWalk := limbWalk_redToGreenJoint (greenSteps := 2) (coprimeFactor := 5) (by omega)
    (by unfold coprimeToSix; decide)
  have hStart : (91 : Nat) = 2 * 3 ^ 2 * 5 + 1 := by decide
  refine ⟨?_, ?_, by unfold isGreenToRedJoint; decide⟩
  · have hOne := hWalk 1 (by omega) (by omega)
    rw [hStart, hOne]
    decide
  · have hTwo := hWalk 2 (by omega) (Nat.le_refl _)
    rw [hStart, hTwo]
    decide

/-- Layer 3, one-green-step branch: \`139 + 144 * index\` lies in \`43 + 48 * index\`. -/
theorem layerThree_oneGreenStep_in_fortyThree_family (index : Nat) :
    139 + 144 * index = 43 + 48 * (2 + 3 * index) := by
  omega

/-- Layer 3, one-green-step branch: \`139 + 144 * index\` is the continuing joint
\`2 * 3 * (6 * (3 + 4 * index) + 5) + 1\`, so its outgoing green segment has length 1. -/
theorem layerThree_oneGreenStep_continuingJoint (index : Nat) :
    139 + 144 * index = redToGreenContinuingJoint 1 (3 + 4 * index) ∧
      threeAdicVal (139 + 144 * index - 1) = 1 := by
  have hForm : 139 + 144 * index = redToGreenContinuingJoint 1 (3 + 4 * index) := by
    unfold redToGreenContinuingJoint
    simp only [Nat.pow_one]
    omega
  refine ⟨hForm, ?_⟩
  rw [hForm]
  exact (redToGreenContinuingJoint_outgoing_factor (greenSteps := 1) (by omega) (3 + 4 * index)).1

/-- Layer 3, one-green-step branch: the next red node \`(8 * node - 5) / 9\` after
\`139 + 144 * index\` is \`123 + 128 * index\`. -/
theorem layerThree_oneGreenStep_nextRed (index : Nat) :
    (8 * (139 + 144 * index) - 5) / 9 = 123 + 128 * index := by
  omega

/-- Layer 3, two-green-step branch: \`91 + 432 * index\` lies in \`43 + 48 * index\`. -/
theorem layerThree_twoGreenSteps_in_fortyThree_family (index : Nat) :
    91 + 432 * index = 43 + 48 * (1 + 9 * index) := by
  omega

/-- Layer 3, two-green-step branch: \`91 + 432 * index\` is the continuing joint
\`2 * 3 ^ 2 * (6 * (4 * index) + 5) + 1\`, so its outgoing green segment has length 2. -/
theorem layerThree_twoGreenSteps_continuingJoint (index : Nat) :
    91 + 432 * index = redToGreenContinuingJoint 2 (4 * index) ∧
      threeAdicVal (91 + 432 * index - 1) = 2 := by
  have hForm : 91 + 432 * index = redToGreenContinuingJoint 2 (4 * index) := by
    unfold redToGreenContinuingJoint
    omega
  refine ⟨hForm, ?_⟩
  rw [hForm]
  exact (redToGreenContinuingJoint_outgoing_factor (greenSteps := 2) (by omega) (4 * index)).1

/-- Layer 3, two-green-step branch: the next red node \`(32 * node - 23) / 27\` after
\`91 + 432 * index\` is \`107 + 512 * index\`. -/
theorem layerThree_twoGreenSteps_nextRed (index : Nat) :
    (32 * (91 + 432 * index) - 23) / 27 = 107 + 512 * index := by
  omega

/-- Layer 4, one-green-step branch: \`427 + 432 * index\` lies in the Layer 3 branch
\`139 + 144 * index\`. -/
theorem layerFour_oneGreenStep_in_layerThree (index : Nat) :
    427 + 432 * index = 139 + 144 * (2 + 3 * index) := by
  omega

/-- Layer 4, one-green-step branch: after \`427 + 432 * index\` the next red node
\`379 + 384 * index\` is back in \`43 + 48 * index\`. -/
theorem layerFour_oneGreenStep_nextRed_back_in_family (index : Nat) :
    (8 * (427 + 432 * index) - 5) / 9 = 379 + 384 * index ∧
      379 + 384 * index = 43 + 48 * (7 + 8 * index) := by
  omega

/-- Layer 4, one-green-step branch: the other two lifts of \`139 + 144 * index\` modulo 432 leave
the family. Lift \`139 + 432 * index\` reaches the red vine \`123 + 384 * index\`; lift
\`283 + 432 * index\` reaches \`251 + 384 * index ≡ 11 (mod 48)\`, a red segment of length ≥ 2. -/
theorem layerFour_oneGreenStep_other_lifts_leave_family (index : Nat) :
    (8 * (139 + 432 * index) - 5) / 9 = 123 + 384 * index ∧
      isVine (123 + 384 * index) ∧
      (8 * (283 + 432 * index) - 5) / 9 = 251 + 384 * index ∧
      (251 + 384 * index) % 48 = 11 := by
  unfold isVine
  omega

/-- Layer 4, two-green-step branch: \`523 + 1296 * index\` lies in the Layer 3 branch
\`91 + 432 * index\`. -/
theorem layerFour_twoGreenSteps_in_layerThree (index : Nat) :
    523 + 1296 * index = 91 + 432 * (1 + 3 * index) := by
  omega

/-- Layer 4, two-green-step branch: after \`523 + 1296 * index\` the next red node
\`619 + 1536 * index\` is back in \`43 + 48 * index\`. -/
theorem layerFour_twoGreenSteps_nextRed_back_in_family (index : Nat) :
    (32 * (523 + 1296 * index) - 23) / 27 = 619 + 1536 * index ∧
      619 + 1536 * index = 43 + 48 * (12 + 32 * index) := by
  omega

/-- Layer 4, two-green-step branch: the other two lifts of \`91 + 432 * index\` modulo 1296 leave
the family. Lift \`91 + 1296 * index\` reaches \`107 + 1536 * index ≡ 11 (mod 48)\`; lift
\`955 + 1296 * index\` reaches the red vine \`1131 + 1536 * index\`. -/
theorem layerFour_twoGreenSteps_other_lifts_leave_family (index : Nat) :
    (32 * (91 + 1296 * index) - 23) / 27 = 107 + 1536 * index ∧
      (107 + 1536 * index) % 48 = 11 ∧
      (32 * (955 + 1296 * index) - 23) / 27 = 1131 + 1536 * index ∧
      isVine (1131 + 1536 * index) := by
  unfold isVine
  omega

/-- Concrete strict lifts of the ladder: each surviving residue is strictly larger than the
previous one, and at least the previous residue plus the previous modulus. -/
theorem concreteLadder_strict_lifts :
    19 ≥ 3 + 8 ∧ 43 ≥ 19 + 24 ∧
      139 ≥ 43 + 48 ∧ 91 ≥ 43 + 48 ∧
      427 ≥ 139 + 144 ∧ 523 ≥ 91 + 432 := by
  omega

/-! ## Part 2 — Coprime 2-adic valuation row preservation -/

/-- Every odd multiplier has a multiplicative inverse modulo every power of 2, stated as an
explicit equation \`multiplier * inverse = 2 ^ exponent * quotient + 1\`. -/
theorem odd_multiplier_inverse_equation {multiplier : Nat} (hOdd : multiplier % 2 = 1) :
    ∀ exponent : Nat, ∃ inverse quotient : Nat,
      multiplier * inverse = 2 ^ exponent * quotient + 1 := by
  intro exponent
  induction exponent with
  | zero =>
    refine ⟨1, multiplier - 1, ?_⟩
    rw [Nat.pow_zero, Nat.one_mul, Nat.mul_one]
    omega
  | succ exponent ih =>
    obtain ⟨inverse, quotient, hEq⟩ := ih
    have hPowSucc : 2 ^ (exponent + 1) = 2 ^ exponent * 2 := Nat.pow_succ 2 exponent
    by_cases hEven : quotient % 2 = 0
    · refine ⟨inverse, quotient / 2, ?_⟩
      have hHalf : quotient = 2 * (quotient / 2) := by omega
      rw [hEq, hPowSucc]
      conv => lhs; rw [hHalf]
      rw [Nat.mul_assoc]
    · refine ⟨inverse + 2 ^ exponent, (quotient + multiplier) / 2, ?_⟩
      have hHalf : quotient + multiplier = 2 * ((quotient + multiplier) / 2) := by omega
      rw [Nat.mul_add, hEq, hPowSucc]
      have hComm : multiplier * 2 ^ exponent = 2 ^ exponent * multiplier := Nat.mul_comm _ _
      rw [hComm]
      calc 2 ^ exponent * quotient + 1 + 2 ^ exponent * multiplier
          = 2 ^ exponent * (quotient + multiplier) + 1 := by
            rw [Nat.mul_add]; omega
        _ = 2 ^ exponent * (2 * ((quotient + multiplier) / 2)) + 1 := by rw [← hHalf]
        _ = 2 ^ exponent * 2 * ((quotient + multiplier) / 2) + 1 := by rw [Nat.mul_assoc]

/-- Every odd multiplier has a multiplicative inverse modulo every power of 2. -/
theorem odd_multiplier_inverse_mod_pow_two {multiplier : Nat} (hOdd : multiplier % 2 = 1)
    (exponent : Nat) : ∃ inverse : Nat, (multiplier * inverse) % 2 ^ exponent = 1 % 2 ^ exponent := by
  obtain ⟨inverse, quotient, hEq⟩ := odd_multiplier_inverse_equation hOdd exponent
  refine ⟨inverse, ?_⟩
  rw [hEq, Nat.add_comm, Nat.mul_comm (2 ^ exponent) quotient, Nat.add_mul_mod_self_right]

/-- A number congruent to \`2 ^ targetValuation\` modulo \`2 ^ (targetValuation + 1)\` has exactly
that 2-adic valuation. -/
theorem twoAdicVal_eq_of_mod_pow_two_succ {value targetValuation : Nat}
    (hMod : value % 2 ^ (targetValuation + 1) = 2 ^ targetValuation) :
    twoAdicVal value = targetValuation := by
  have hPowSucc : 2 ^ (targetValuation + 1) = 2 ^ targetValuation * 2 := Nat.pow_succ 2 targetValuation
  have hSplit : value = 2 ^ (targetValuation + 1) * (value / 2 ^ (targetValuation + 1)) +
      2 ^ targetValuation := by
    have := Nat.div_add_mod value (2 ^ (targetValuation + 1))
    omega
  have hFactor : value = 2 ^ targetValuation * (2 * (value / 2 ^ (targetValuation + 1)) + 1) := by
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, ← hPowSucc]
    omega
  rw [hFactor, twoAdicVal_pow_two_mul_odd targetValuation (by omega)]

/-- \`target + modulus - offsetRemainder + offsetRemainder\` is \`target\` plus a multiple of
\`modulus\`, when \`offsetRemainder < modulus\`. -/
theorem add_complement_mod (target modulus offsetRemainder : Nat)
    (hLt : offsetRemainder < modulus) :
    (target + modulus - offsetRemainder + offsetRemainder) % modulus = target % modulus := by
  have hEq : target + modulus - offsetRemainder + offsetRemainder = target + modulus * 1 := by
    omega
  rw [hEq, Nat.add_mul_mod_self_left]

/-- **Key lemma.** For every odd multiplier, every offset and every target valuation, the sampled
2-adic row \`twoAdicVal (multiplier * index + offset)\` hits that valuation at arbitrarily large
indices, hence infinitely often. Coprime sampling preserves the 2-adic ruler up to a shift. -/
theorem odd_affine_twoAdicVal_infinite {multiplier : Nat} (hOdd : multiplier % 2 = 1)
    (offset targetValuation bound : Nat) :
    ∃ index, bound ≤ index ∧
      twoAdicVal (multiplier * index + offset) = targetValuation := by
  let modulus := 2 ^ (targetValuation + 1)
  have hModulusPos : 0 < modulus := Nat.pow_pos (by omega)
  have hTargetLt : 2 ^ targetValuation < modulus := by
    show 2 ^ targetValuation < 2 ^ (targetValuation + 1)
    rw [Nat.pow_succ]
    have : 0 < 2 ^ targetValuation := Nat.pow_pos (by omega)
    omega
  obtain ⟨inverse, quotient, hEq⟩ :=
    odd_multiplier_inverse_equation hOdd (targetValuation + 1)
  -- choose \`base\` so that \`multiplier * base + offset ≡ 2 ^ targetValuation (mod modulus)\`
  let targetResidue := (2 ^ targetValuation + modulus - offset % modulus) % modulus
  let base := inverse * targetResidue
  have hBaseMod : (multiplier * base + offset) % modulus = 2 ^ targetValuation := by
    have hProd : multiplier * base = modulus * (quotient * targetResidue) + targetResidue := by
      show multiplier * (inverse * targetResidue) = _
      rw [← Nat.mul_assoc, hEq, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    have hOffSplit : offset = modulus * (offset / modulus) + offset % modulus :=
      (Nat.div_add_mod offset modulus).symm
    have hSum : multiplier * base + offset =
        modulus * (quotient * targetResidue + offset / modulus) +
          (targetResidue + offset % modulus) := by
      rw [hProd, Nat.mul_add]
      omega
    rw [hSum, Nat.mul_add_mod]
    show ((2 ^ targetValuation + modulus - offset % modulus) % modulus + offset % modulus) %
      modulus = 2 ^ targetValuation
    rw [Nat.mod_add_mod, add_complement_mod _ _ _ (Nat.mod_lt _ hModulusPos)]
    exact Nat.mod_eq_of_lt hTargetLt
  refine ⟨base + (bound + 1) * modulus, ?_, ?_⟩
  · have : bound + 1 ≤ (bound + 1) * modulus := Nat.le_mul_of_pos_right _ hModulusPos
    omega
  · apply twoAdicVal_eq_of_mod_pow_two_succ
    show (multiplier * (base + (bound + 1) * modulus) + offset) % modulus = 2 ^ targetValuation
    have hEq2 : multiplier * (base + (bound + 1) * modulus) + offset =
        multiplier * base + offset + modulus * (multiplier * (bound + 1)) := by
      rw [Nat.mul_add, Nat.mul_left_comm multiplier (bound + 1) modulus]
      ac_rfl
    rw [hEq2, Nat.add_mul_mod_self_left]
    exact hBaseMod

/-- Example: the sampled row \`twoAdicVal (5 * index + 3)\` hits every target valuation infinitely
often, exactly like the original 2-adic ruler. -/
theorem sampledRow_five_mul_add_three_hits_every_valuation (targetValuation bound : Nat) :
    ∃ index, bound ≤ index ∧ twoAdicVal (5 * index + 3) = targetValuation :=
  odd_affine_twoAdicVal_infinite (by omega) 3 targetValuation bound

/-- Example: \`5 * index + 5 = 5 * (index + 1)\` has exactly the original 2-adic row, unshifted. -/
theorem sampledRow_five_mul_add_five_eq_original (index : Nat) :
    twoAdicVal (5 * index + 5) = twoAdicVal (index + 1) := by
  rw [show 5 * index + 5 = 5 * (index + 1) by omega]
  exact twoAdicVal_odd_mul (by omega) (index + 1)

/-! ## Part 3 — Nested filter towers -/

/-- A nested filter tower: at each layer a modulus and a residue below it; each modulus divides
the next, and each residue reduces to the previous residue. -/
structure FilterTower where
  modulus : Nat → Nat
  residue : Nat → Nat
  modulus_pos : ∀ layer, 0 < modulus layer
  residue_lt_modulus : ∀ layer, residue layer < modulus layer
  modulus_dvd_succ : ∀ layer, modulus layer ∣ modulus (layer + 1)
  residue_compat : ∀ layer, residue (layer + 1) % modulus layer = residue layer

namespace FilterTower

/-- Each modulus divides every later modulus. -/
theorem modulus_dvd_add (tower : FilterTower) (layer : Nat) :
    ∀ steps, tower.modulus layer ∣ tower.modulus (layer + steps) := by
  intro steps
  induction steps with
  | zero => exact Nat.dvd_refl _
  | succ steps ih =>
    have hNext := tower.modulus_dvd_succ (layer + steps)
    rw [show layer + (steps + 1) = layer + steps + 1 by omega]
    exact Nat.dvd_trans ih hNext

/-- Each modulus divides every later modulus (ordered form). -/
theorem modulus_dvd_of_le (tower : FilterTower) {layer laterLayer : Nat} (hLe : layer ≤ laterLayer) :
    tower.modulus layer ∣ tower.modulus laterLayer := by
  have := tower.modulus_dvd_add layer (laterLayer - layer)
  rwa [show layer + (laterLayer - layer) = laterLayer by omega] at this

/-- Each later residue reduces to every earlier residue. -/
theorem residue_compat_of_le (tower : FilterTower) {layer laterLayer : Nat}
    (hLe : layer ≤ laterLayer) :
    tower.residue laterLayer % tower.modulus layer = tower.residue layer := by
  induction laterLayer with
  | zero =>
    have : layer = 0 := by omega
    subst this
    exact Nat.mod_eq_of_lt (tower.residue_lt_modulus 0)
  | succ laterLayer ih =>
    by_cases hEq : layer = laterLayer + 1
    · subst hEq
      exact Nat.mod_eq_of_lt (tower.residue_lt_modulus _)
    · have hLe' : layer ≤ laterLayer := by omega
      have hDvd : tower.modulus layer ∣ tower.modulus laterLayer := tower.modulus_dvd_of_le hLe'
      have hStep := tower.residue_compat laterLayer
      calc tower.residue (laterLayer + 1) % tower.modulus layer
          = tower.residue (laterLayer + 1) % tower.modulus laterLayer % tower.modulus layer := by
            rw [Nat.mod_mod_of_dvd _ hDvd]
        _ = tower.residue laterLayer % tower.modulus layer := by rw [hStep]
        _ = tower.residue layer := ih hLe'

/-- Residues never decrease along the tower. -/
theorem residue_le_succ (tower : FilterTower) (layer : Nat) :
    tower.residue layer ≤ tower.residue (layer + 1) := by
  have h := tower.residue_compat layer
  have hSplit := Nat.div_add_mod (tower.residue (layer + 1)) (tower.modulus layer)
  omega

/-- Residues are monotone along the tower. -/
theorem residue_mono (tower : FilterTower) {layer laterLayer : Nat} (hLe : layer ≤ laterLayer) :
    tower.residue layer ≤ tower.residue laterLayer := by
  induction laterLayer with
  | zero =>
    have : layer = 0 := by omega
    subst this
    exact Nat.le_refl _
  | succ laterLayer ih =>
    by_cases hEq : layer = laterLayer + 1
    · subst hEq
      exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (tower.residue_le_succ laterLayer)

/-- **Strict-lift residue growth.** If the next layer rejects the zero lift, the surviving
residue grows by at least the previous modulus. -/
theorem strict_lift_grows_by_modulus (tower : FilterTower) {layer : Nat}
    (hStrict : tower.residue (layer + 1) ≠ tower.residue layer) :
    tower.residue (layer + 1) ≥ tower.residue layer + tower.modulus layer := by
  have h := tower.residue_compat layer
  have hSplit := Nat.div_add_mod (tower.residue (layer + 1)) (tower.modulus layer)
  have hQuotientPos : 1 ≤ tower.residue (layer + 1) / tower.modulus layer := by
    rcases Nat.eq_zero_or_pos (tower.residue (layer + 1) / tower.modulus layer) with hZero | hPos
    · exfalso
      apply hStrict
      rw [hZero, Nat.mul_zero] at hSplit
      omega
    · exact hPos
  have := Nat.mul_le_mul_left (tower.modulus layer) hQuotientPos
  omega

/-- A node satisfying the layer-\`depth\` condition satisfies every earlier layer. -/
theorem satisfies_prefix_of_satisfies_depth (tower : FilterTower) {node depth layer : Nat}
    (hLe : layer ≤ depth) (hDepth : node % tower.modulus depth = tower.residue depth) :
    node % tower.modulus layer = tower.residue layer := by
  have hDvd := tower.modulus_dvd_of_le hLe
  have hCompat := tower.residue_compat_of_le hLe
  calc node % tower.modulus layer
      = node % tower.modulus depth % tower.modulus layer := by rw [Nat.mod_mod_of_dvd _ hDvd]
    _ = tower.residue depth % tower.modulus layer := by rw [hDepth]
    _ = tower.residue layer := hCompat

/-- **Finite-prefix non-emptiness.** Every finite prefix \`0 .. depth\` has solutions
\`residue depth + step * modulus depth\` beyond every bound, and they are positive. -/
theorem finite_prefix_has_unbounded_positive_solutions (tower : FilterTower)
    (depth bound : Nat) :
    ∃ node, bound ≤ node ∧ 0 < node ∧
      ∀ layer, layer ≤ depth → node % tower.modulus layer = tower.residue layer := by
  have hModulusPos := tower.modulus_pos depth
  refine ⟨tower.residue depth + (bound + 1) * tower.modulus depth, ?_, ?_, ?_⟩
  · have : bound + 1 ≤ (bound + 1) * tower.modulus depth := Nat.le_mul_of_pos_right _ hModulusPos
    omega
  · have : bound + 1 ≤ (bound + 1) * tower.modulus depth := Nat.le_mul_of_pos_right _ hModulusPos
    omega
  · intro layer hLe
    apply tower.satisfies_prefix_of_satisfies_depth hLe
    rw [Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt (tower.residue_lt_modulus depth)

/-- A tower that rejects the zero lift infinitely often has residues that keep growing past
every layer. -/
theorem residue_grows_past_of_strict_lifts_infinitely_often (tower : FilterTower)
    (hInfinitelyOften : ∀ startLayer, ∃ layer, startLayer ≤ layer ∧
      tower.residue (layer + 1) ≠ tower.residue layer) :
    ∀ startLayer, ∃ layer, startLayer ≤ layer ∧
      tower.residue startLayer < tower.residue layer := by
  intro startLayer
  obtain ⟨layer, hLe, hStrict⟩ := hInfinitelyOften startLayer
  have hGrow := tower.strict_lift_grows_by_modulus hStrict
  have hPos := tower.modulus_pos layer
  have hMono := tower.residue_mono hLe
  exact ⟨layer + 1, by omega, by omega⟩

/-- **Strictly lifting residues are unbounded.** If the zero lift is rejected infinitely often,
the residue exceeds every bound at some layer. -/
theorem strictly_lifting_residue_unbounded (tower : FilterTower)
    (hInfinitelyOften : ∀ startLayer, ∃ layer, startLayer ≤ layer ∧
      tower.residue (layer + 1) ≠ tower.residue layer) :
    ∀ bound, ∃ layer, bound < tower.residue layer := by
  intro bound
  induction bound with
  | zero =>
    obtain ⟨layer, _, hGrow⟩ := tower.residue_grows_past_of_strict_lifts_infinitely_often
      hInfinitelyOften 0
    exact ⟨layer, by omega⟩
  | succ bound ih =>
    obtain ⟨earlier, hEarlier⟩ := ih
    obtain ⟨layer, _, hGrow⟩ := tower.residue_grows_past_of_strict_lifts_infinitely_often
      hInfinitelyOften earlier
    exact ⟨layer, by omega⟩

/-- If every step rejects the zero lift, the residue sequence is strictly increasing. -/
theorem strictly_lifting_residue_strictly_increasing (tower : FilterTower)
    (hEveryStep : ∀ layer, tower.residue (layer + 1) ≠ tower.residue layer) :
    ∀ layer, tower.residue layer < tower.residue (layer + 1) := by
  intro layer
  have hGrow := tower.strict_lift_grows_by_modulus (hEveryStep layer)
  have hPos := tower.modulus_pos layer
  omega

/-- If every step rejects the zero lift, the zero lift is rejected infinitely often. -/
theorem strict_lifts_infinitely_often_of_every_step (tower : FilterTower)
    (hEveryStep : ∀ layer, tower.residue (layer + 1) ≠ tower.residue layer) :
    ∀ startLayer, ∃ layer, startLayer ≤ layer ∧
      tower.residue (layer + 1) ≠ tower.residue layer :=
  fun startLayer => ⟨startLayer, Nat.le_refl _, hEveryStep startLayer⟩

/-- If every step rejects the zero lift, the residues are unbounded. -/
theorem strictly_lifting_residue_unbounded_of_every_step (tower : FilterTower)
    (hEveryStep : ∀ layer, tower.residue (layer + 1) ≠ tower.residue layer) :
    ∀ bound, ∃ layer, bound < tower.residue layer :=
  tower.strictly_lifting_residue_unbounded
    (tower.strict_lifts_infinitely_often_of_every_step hEveryStep)

/-- Any node satisfying every layer is an upper bound for every residue. -/
theorem residue_le_node_of_satisfies_all (tower : FilterTower) {node : Nat}
    (hAll : ∀ layer, node % tower.modulus layer = tower.residue layer) (layer : Nat) :
    tower.residue layer ≤ node := by
  have h := hAll layer
  have := Nat.mod_le node (tower.modulus layer)
  omega

/-- If the residues are unbounded, no natural number satisfies every layer. -/
theorem infinite_intersection_empty_of_residue_unbounded (tower : FilterTower)
    (hUnbounded : ∀ bound, ∃ layer, bound < tower.residue layer) :
    ¬ ∃ node, ∀ layer, node % tower.modulus layer = tower.residue layer := by
  rintro ⟨node, hAll⟩
  obtain ⟨layer, hLayer⟩ := hUnbounded node
  have := tower.residue_le_node_of_satisfies_all hAll layer
  omega

/-- **Main theorem.** For any filter tower that rejects the zero lift infinitely often:
1. every finite prefix \`0 .. depth\` is satisfied by positive nodes beyond every bound;
2. no natural number satisfies all layers at once. -/
theorem filterTower_finite_nonempty_infinite_empty (tower : FilterTower)
    (hInfinitelyOften : ∀ startLayer, ∃ layer, startLayer ≤ layer ∧
      tower.residue (layer + 1) ≠ tower.residue layer) :
    (∀ depth bound, ∃ node, bound ≤ node ∧ 0 < node ∧
        ∀ layer, layer ≤ depth → node % tower.modulus layer = tower.residue layer) ∧
    (¬ ∃ node, ∀ layer, node % tower.modulus layer = tower.residue layer) :=
  ⟨fun depth bound => tower.finite_prefix_has_unbounded_positive_solutions depth bound,
    tower.infinite_intersection_empty_of_residue_unbounded
      (tower.strictly_lifting_residue_unbounded hInfinitelyOften)⟩

/-- Corollary: the same conclusion when every step rejects the zero lift. -/
theorem filterTower_finite_nonempty_infinite_empty_of_every_step (tower : FilterTower)
    (hEveryStep : ∀ layer, tower.residue (layer + 1) ≠ tower.residue layer) :
    (∀ depth bound, ∃ node, bound ≤ node ∧ 0 < node ∧
        ∀ layer, layer ≤ depth → node % tower.modulus layer = tower.residue layer) ∧
    (¬ ∃ node, ∀ layer, node % tower.modulus layer = tower.residue layer) :=
  tower.filterTower_finite_nonempty_infinite_empty
    (tower.strict_lifts_infinitely_often_of_every_step hEveryStep)

/-- Stabilizing contrast: if the zero lift is kept from some layer onward, the residue is
constant from there on, and that constant residue satisfies every layer. So the
"infinitely often" hypothesis is essential. -/
theorem residue_stabilizes_of_zero_lift_forever (tower : FilterTower) {stableLayer : Nat}
    (hStable : ∀ layer, stableLayer ≤ layer → tower.residue (layer + 1) = tower.residue layer) :
    ∀ layer, stableLayer ≤ layer → tower.residue layer = tower.residue stableLayer := by
  intro layer hLe
  induction layer with
  | zero =>
    have : stableLayer = 0 := by omega
    subst this
    rfl
  | succ layer ih =>
    by_cases hEq : stableLayer = layer + 1
    · subst hEq
      rfl
    · rw [hStable layer (by omega)]
      exact ih (by omega)

/-- If the zero lift is kept from \`stableLayer\` onward, the residue at \`stableLayer\` satisfies
every layer of the tower. -/
theorem stabilized_residue_satisfies_all_layers (tower : FilterTower) {stableLayer : Nat}
    (hStable : ∀ layer, stableLayer ≤ layer → tower.residue (layer + 1) = tower.residue layer) :
    ∀ layer, tower.residue stableLayer % tower.modulus layer = tower.residue layer := by
  intro layer
  by_cases hLe : layer ≤ stableLayer
  · exact tower.residue_compat_of_le hLe
  · have hConst := tower.residue_stabilizes_of_zero_lift_forever hStable layer (by omega)
    rw [hConst]
    rw [← hConst]
    exact Nat.mod_eq_of_lt (tower.residue_lt_modulus layer)

end FilterTower

end LeanStructural
