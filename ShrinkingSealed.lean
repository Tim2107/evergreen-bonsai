import LimbWords

/-!
# ShrinkingSealed: Step-0 Gap Identity and Universal Sealing of All Shrinking Scion Candidates

Pure `Nat` formalization in Goldie's botanical naming (`0 sorry`, standard axioms only).

Two exact results:
1. **Bearer-to-sprout gap (`sprout_gap_from_bearer`, `selfGrafting_zero_step_impossible`)**:
   For any positive bearer `bearer > 0`, the created blue seed `sprout bearer = 4 * bearer + 1`
   satisfies `sprout bearer - bearer = 3 * bearer + 1 ≥ 4`, so `sprout bearer ≠ bearer`.
   This rules out step-0 self-grafting (`bearerIdx = 0`, where `bearer = seed`).
   (After red shoots, `bearer` can drop below `seed / 4`, so `sprout bearer - seed` can be negative
   and is NOT `3 * bearer + 1` in general.)
2. **Universal sealing of every shrinking scion candidate (`all_shrinking_scion_candidates_sealed`)**:
   For ANY limb word `word` of ANY segment count and ANY bearer position `bearerIdx` (vine-tip,
   neck, or collar) whose prefix `prefixWord = word.take bearerIdx` is shrinking
   (`2 ^ (totalDoublings prefixWord + 2) ≤ 3 ^ prefixWord.length`), the exact pure-`Nat` walk
   identity
     `3 ^ prefixWord.length * bearer + wordOffset prefixWord = 2 ^ (totalDoublings prefixWord) * seed`
   with `4 * wordOffset prefixWord > 3 ^ prefixWord.length` forces
     `sprout bearer < seed`,
   hence `¬ selfGrafting word seed bearerIdx` for ALL positive seeds `seed`.
-/

namespace LeanStructural

/-! ## Part 1: Bearer-to-created-seed gap (rules out `bearer = seed`, i.e. step 0) -/

/-- The gap between a bearer and the blue seed it creates (`4 * bearer + 1`) is `3 * bearer + 1`. -/
theorem sprout_gap_from_bearer (bearer : Nat) :
    sprout bearer - bearer = 3 * bearer + 1 := by
  unfold sprout
  omega

/-- For every positive bearer, `3 * bearer + 1 ≥ 4`, so the bearer-to-created-seed gap is never zero. -/
theorem sprout_gap_ge_four (bearer : Nat) (hPos : bearer > 0) :
    sprout bearer - bearer ≥ 4 := by
  unfold sprout
  omega

/-- No bearer can ever equal its own created blue seed `4 * bearer + 1`. -/
theorem sprout_ne_bearer (bearer : Nat) :
    sprout bearer ≠ bearer := by
  unfold sprout
  omega

/-- Step-0 self-grafting (`bearerIdx = 0`, where `bearer = seed`) is impossible for every limb. -/
theorem selfGrafting_zero_step_impossible (word : LimbWord) (seed : Nat) :
    ¬ selfGrafting word seed 0 := by
  intro hGraft
  rcases hGraft with ⟨_, _, bearer, hNode, hSprout⟩
  simp [nodeAtStep, followWord] at hNode
  subst hNode
  exact sprout_ne_bearer seed hSprout

/-! ## Part 2: Exact pure-`Nat` linear walk identity for ANY limb word -/

/-- Multiplier of a single shoot step: `2` for a short shoot (`R`), `4` for a long shoot (`G`). -/
def stepMultiplier : SegmentStep → Nat
  | SegmentStep.shortStep => 2
  | SegmentStep.longStep => 4

/-- `stepMultiplier step = 2 ^ (doublingCost step)`. -/
theorem stepMultiplier_eq_pow (step : SegmentStep) :
    stepMultiplier step = 2 ^ (doublingCost step) := by
  cases step <;> rfl

/-- Single checked shoot step satisfies the exact pure-`Nat` equation
`3 * next + 1 = stepMultiplier step * node`. -/
theorem applyStep_exact_eq (step : SegmentStep) (node next : Nat)
    (hStep : applyStep step node = some next) :
    3 * next + 1 = stepMultiplier step * node := by
  cases step with
  | shortStep =>
    simp [applyStep, shortShoot, shortShootRaw] at hStep
    rcases hStep with ⟨⟨_, hMod3⟩, rfl⟩
    simp [stepMultiplier]
    omega
  | longStep =>
    simp [applyStep, longShoot, longShootRaw] at hStep
    rcases hStep with ⟨⟨_, hMod3, hGe⟩, rfl⟩
    simp [stepMultiplier]
    omega

/-- Exact positive offset `wordOffset word` in
`3 ^ word.length * target + wordOffset word = 2 ^ (totalDoublings word) * start`.
Matches `followWord (step :: rest)` by recursion on the head:
if `3 * mid + 1 = 2^d * start` and `3^L * target + C_rest = 2^D * mid`,
multiplying the second by `3` and substituting `3 * mid = 2^d * start - 1` gives
`3^(L+1) * target + (3 * C_rest + 2^D) = 2^(d + D) * start`. -/
def wordOffset : LimbWord → Nat
  | [] => 0
  | _ :: rest => 3 * wordOffset rest + 2 ^ (totalDoublings rest)

/-- Exact pure-`Nat` linear walk identity for every limb word of any length and any segment count. -/
theorem followWord_exact_identity (word : LimbWord) :
    ∀ start target : Nat,
      followWord word start = some target →
      3 ^ word.length * target + wordOffset word = 2 ^ (totalDoublings word) * start := by
  induction word with
  | nil =>
    intro start target hFollow
    simp [followWord, wordOffset, totalDoublings] at hFollow ⊢
    exact hFollow.symm
  | cons step rest ih =>
    intro start target hFollow
    simp [followWord] at hFollow
    cases hStep : applyStep step start with
    | none =>
      simp [hStep] at hFollow
    | some mid =>
      simp [hStep] at hFollow
      have hMid := applyStep_exact_eq step start mid hStep
      rw [stepMultiplier_eq_pow] at hMid
      have hRest := ih mid target hFollow
      have h1 : 3 * (3 ^ rest.length * target + wordOffset rest) = 3 * (2 ^ totalDoublings rest * mid) :=
        congrArg (fun x => 3 * x) hRest
      have h2 : 3 * (2 ^ totalDoublings rest * mid) + 2 ^ totalDoublings rest =
          2 ^ totalDoublings rest * (3 * mid + 1) := by
        rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm 3 (2 ^ totalDoublings rest), Nat.mul_assoc]
      have h3 : 2 ^ totalDoublings rest * (3 * mid + 1) =
          2 ^ (doublingCost step + totalDoublings rest) * start := by
        rw [hMid, ← Nat.mul_assoc, Nat.pow_add, Nat.mul_comm (2 ^ totalDoublings rest) (2 ^ doublingCost step)]
      have hPow3 : 3 ^ (rest.length + 1) = 3 * 3 ^ rest.length := by
        rw [Nat.pow_succ, Nat.mul_comm]
      simp only [List.length_cons, totalDoublings, wordOffset, hPow3]
      calc
        3 * 3 ^ rest.length * target + (3 * wordOffset rest + 2 ^ totalDoublings rest)
            = 3 * (3 ^ rest.length * target + wordOffset rest) + 2 ^ totalDoublings rest := by
              rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]
        _ = 3 * (2 ^ totalDoublings rest * mid) + 2 ^ totalDoublings rest := by
              rw [h1]
        _ = 2 ^ totalDoublings rest * (3 * mid + 1) := h2
        _ = 2 ^ (doublingCost step + totalDoublings rest) * start := h3

/-- Helper: `totalDoublings word ≥ word.length`, because every shoot adds at least 1 doubling. -/
theorem totalDoublings_ge_length (word : LimbWord) :
    totalDoublings word ≥ word.length := by
  induction word with
  | nil => simp [totalDoublings]
  | cons step rest ih =>
    cases step <;> simp [totalDoublings, doublingCost] <;> omega

/-- Crucial strict offset bound: for every non-empty limb word,
`4 * wordOffset word > 3 ^ word.length`. -/
theorem four_mul_wordOffset_gt_three_pow (word : LimbWord) (hNonEmpty : word ≠ []) :
    4 * wordOffset word > 3 ^ word.length := by
  cases word with
  | nil => exact False.elim (hNonEmpty rfl)
  | cons step rest =>
    clear hNonEmpty
    induction rest generalizing step with
    | nil =>
      simp [wordOffset, totalDoublings]
    | cons step2 rest2 ih =>
      have hSub : 4 * wordOffset (step2 :: rest2) > 3 ^ (step2 :: rest2).length := ih step2
      have hPos2 : 2 ^ totalDoublings (step2 :: rest2) ≥ 1 := Nat.one_le_two_pow
      have hPow3 : 3 ^ (step :: step2 :: rest2).length = 3 * 3 ^ (step2 :: rest2).length := by
        simp only [List.length_cons, Nat.pow_succ]
        rw [Nat.mul_comm]
      rw [hPow3]
      simp only [wordOffset] at hSub ⊢
      omega

/-! ## Part 3: Universal Sealing of ALL Shrinking Scion Candidates -/

/-- For ANY non-empty shrinking prefix (`2 ^ (totalDoublings prefixWord + 2) ≤ 3 ^ prefixWord.length`),
the created blue seed `sprout bearer = 4 * bearer + 1` is STRICTLY smaller than `seed`. -/
theorem shrinking_prefix_sprout_lt_seed
    (prefixWord : LimbWord) (seed bearer : Nat)
    (hNonEmpty : prefixWord ≠ [])
    (hWalk : followWord prefixWord seed = some bearer)
    (hShrink : 2 ^ (totalDoublings prefixWord + 2) ≤ 3 ^ prefixWord.length) :
    sprout bearer < seed := by
  have hId := followWord_exact_identity prefixWord seed bearer hWalk
  have hOff := four_mul_wordOffset_gt_three_pow prefixWord hNonEmpty
  have h4Id :
      4 * (3 ^ prefixWord.length * bearer + wordOffset prefixWord) =
      4 * (2 ^ totalDoublings prefixWord * seed) :=
    congrArg (fun x => 4 * x) hId
  have hPow2 : 4 * 2 ^ totalDoublings prefixWord = 2 ^ (totalDoublings prefixWord + 2) := by
    rw [Nat.pow_add, Nat.mul_comm]
  have hLeft :
      3 ^ prefixWord.length * sprout bearer + 4 * wordOffset prefixWord =
      2 ^ (totalDoublings prefixWord + 2) * seed + 3 ^ prefixWord.length := by
    unfold sprout
    calc
      3 ^ prefixWord.length * (4 * bearer + 1) + 4 * wordOffset prefixWord
          = 4 * (3 ^ prefixWord.length * bearer + wordOffset prefixWord) + 3 ^ prefixWord.length := by
            rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (3 ^ prefixWord.length) 4,
                Nat.mul_assoc, Nat.add_right_comm]
      _ = 4 * (2 ^ totalDoublings prefixWord * seed) + 3 ^ prefixWord.length := by
            rw [h4Id]
      _ = 2 ^ (totalDoublings prefixWord + 2) * seed + 3 ^ prefixWord.length := by
            rw [← Nat.mul_assoc, hPow2]
  have hScaledLt :
      3 ^ prefixWord.length * sprout bearer < 3 ^ prefixWord.length * seed := by
    have hMono : 2 ^ (totalDoublings prefixWord + 2) * seed ≤ 3 ^ prefixWord.length * seed :=
      Nat.mul_le_mul_right seed hShrink
    omega
  have hPowPos : 3 ^ prefixWord.length > 0 := Nat.pow_pos (by decide : 3 > 0)
  exact Nat.lt_of_mul_lt_mul_left hScaledLt

/-- **Universal Shrinking Sealing Theorem:**
For ANY limb word of ANY segment count and ANY bearer position (vine-tip, neck, or collar),
if the prefix up to that bearer is shrinking (`2 ^ (totalDoublings prefixWord + 2) ≤ 3 ^ prefixWord.length`),
then self-grafting is IMPOSSIBLE for every positive seed. -/
theorem all_shrinking_scion_candidates_sealed
    (word : LimbWord) (seed bearerIdx : Nat)
    (hShrink : 2 ^ (totalDoublings (word.take bearerIdx) + 2) ≤ 3 ^ (word.take bearerIdx).length) :
    ¬ selfGrafting word seed bearerIdx := by
  cases hIdx : bearerIdx with
  | zero =>
    exact selfGrafting_zero_step_impossible word seed
  | succ k =>
    intro hGraft
    rcases hGraft with ⟨_, hLen, bearer, hNode, hSprout⟩
    have hNonEmpty : word.take (k + 1) ≠ [] := by
      intro hNil
      have hLenEq : (word.take (k + 1)).length = 0 := by simp [hNil]
      rw [List.length_take] at hLenEq
      omega
    have hLt := shrinking_prefix_sprout_lt_seed (word.take (k + 1)) seed bearer hNonEmpty hNode (by simpa [hIdx] using hShrink)
    omega

end LeanStructural
