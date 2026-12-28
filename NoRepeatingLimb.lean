import Branching
import LimbWords
import Spacing

/-!
# NoRepeatingLimb: A Word Repeated Forever Pins Its Start

Pure `Nat` formalization. A limb word is followed with the existing checked
`followWord`. Repeating one non-empty word forever is possible only when that
word carries its starting node back to itself.

The proof never leaves `Nat`:
- each successful word satisfies
  `3 ^ word.length * endNode + wordOffset word = 2 ^ totalDoublings word * startNode`,
  with `wordOffset word > 0` whenever the word is non-empty;
- consecutive gaps between repeated applications of the same word satisfy
  `3 ^ word.length * nextGap = 2 ^ totalDoublings word * previousGap`;
- therefore `3 ^ (repetitions * word.length)` divides the first gap, for every
  repetition count, so that first gap is zero.

A bounded segment length does **not** force an infinite segment sequence to be
eventually periodic. This file rules out every orbit that repeats one fixed word
forever, and every orbit that does so after a finite prefix. It does not rule out
aperiodic sequences of short segments.
-/

namespace LeanStructural

/-- Offset accumulated by a limb word in the exact linear equation
`3 ^ word.length * endNode + wordOffset word = 2 ^ totalDoublings word * startNode`. -/
def wordOffset : LimbWord → Nat
  | [] => 0
  | _step :: rest => 3 * wordOffset rest + 2 ^ totalDoublings rest

/-- Node reached after applying `word` exactly `repetitions` times, if every
application succeeds. `none` means some application hit a vine or an invalid source. -/
def repeatedFollow (word : LimbWord) (startNode : Nat) : Nat → Option Nat
  | 0 => some startNode
  | repetitions + 1 => (repeatedFollow word startNode repetitions).bind (followWord word)

/-- `startNode` can repeat `word` validly for every repetition count. -/
def repeatsWordForever (word : LimbWord) (startNode : Nat) : Prop :=
  ∀ repetitions, ∃ node, repeatedFollow word startNode repetitions = some node

theorem wordOffset_pos_of_nonempty {word : LimbWord} (hLen : word.length ≥ 1) :
    wordOffset word > 0 := by
  cases word with
  | nil => simp at hLen
  | cons _step rest =>
    simp only [wordOffset]
    have hPow : 2 ^ totalDoublings rest ≥ 1 := Nat.one_le_pow _ _ (by decide)
    omega

/-- Exact linear equation for any finite limb word that can be followed. -/
theorem followWord_exact_linear_equation : ∀ (word : LimbWord) {startNode endNode : Nat},
    followWord word startNode = some endNode →
    3 ^ word.length * endNode + wordOffset word =
      2 ^ totalDoublings word * startNode := by
  intro word
  induction word with
  | nil =>
    intro startNode endNode hFollow
    simp only [followWord, Option.some.injEq] at hFollow
    subst hFollow
    simp [wordOffset, totalDoublings]
  | cons step rest ih =>
    intro startNode endNode hFollow
    simp only [followWord] at hFollow
    cases hStep : applyStep step startNode with
    | none => simp [hStep] at hFollow
    | some midNode =>
      simp [hStep] at hFollow
      have hStepEq := applyStep_exact_equation hStep
      have hRestEq := ih hFollow
      simp only [List.length_cons, totalDoublings, wordOffset, Nat.pow_succ, Nat.pow_add]
      calc
        3 ^ rest.length * 3 * endNode + (3 * wordOffset rest + 2 ^ totalDoublings rest)
            = 3 * (3 ^ rest.length * endNode + wordOffset rest) + 2 ^ totalDoublings rest := by
              rw [Nat.mul_add]
              ac_rfl
        _ = 3 * (2 ^ totalDoublings rest * midNode) + 2 ^ totalDoublings rest := by
              rw [hRestEq]
        _ = 2 ^ totalDoublings rest * (3 * midNode + 1) := by
              rw [Nat.mul_add, Nat.mul_one]
              ac_rfl
        _ = 2 ^ totalDoublings rest * (2 ^ doublingCost step * startNode) := by
              rw [hStepEq]
        _ = 2 ^ doublingCost step * 2 ^ totalDoublings rest * startNode := by
              ac_rfl

theorem repeatedFollow_succ (word : LimbWord) (startNode repetitions : Nat) :
    repeatedFollow word startNode (repetitions + 1) =
      (repeatedFollow word startNode repetitions).bind (followWord word) :=
  rfl

theorem repeatedFollow_zero (word : LimbWord) (startNode : Nat) :
    repeatedFollow word startNode 0 = some startNode :=
  rfl

theorem repeatedFollow_step {word : LimbWord} {startNode repetitions node nextNode : Nat}
    (hNode : repeatedFollow word startNode repetitions = some node)
    (hNext : repeatedFollow word startNode (repetitions + 1) = some nextNode) :
    followWord word node = some nextNode := by
  rw [repeatedFollow_succ, hNode] at hNext
  simpa using hNext

theorem three_pow_gt_self : ∀ exponent : Nat, 3 ^ exponent > exponent := by
  intro exponent
  induction exponent with
  | zero => decide
  | succ exponent ih =>
    have hPow : 3 ^ (exponent + 1) = 3 ^ exponent * 3 := Nat.pow_succ 3 exponent
    have hPos : 3 ^ exponent ≥ 1 := Nat.one_le_pow _ _ (by decide)
    omega

/-- A natural number divisible by every power of 3 is zero. -/
theorem eq_zero_of_every_three_pow_dvd {gap : Nat}
    (hDvd : ∀ exponent, 3 ^ exponent ∣ gap) : gap = 0 := by
  by_cases hZero : gap = 0
  · exact hZero
  · have hPos : gap ≥ 1 := by omega
    rcases hDvd gap with ⟨quotient, hQuot⟩
    have hBig : 3 ^ gap > gap := three_pow_gt_self gap
    have hQuotPos : quotient ≥ 1 := by
      by_cases hQ : quotient = 0
      · rw [hQ, Nat.mul_zero] at hQuot
        omega
      · omega
    have hLe : 3 ^ gap ≤ gap := by
      have hMul : 3 ^ gap * 1 ≤ 3 ^ gap * quotient := Nat.mul_le_mul_left _ hQuotPos
      omega
    omega

theorem three_pow_le_three_pow_mul_length {repetitions length : Nat} (hLen : length ≥ 1) :
    repetitions ≤ repetitions * length := by
  have h := Nat.mul_le_mul_left repetitions hLen
  simpa using h

/-- Nondecreasing repeated applications stay nondecreasing, and
`3 ^ (repetitions * word.length) * gap_repetitions =
  2 ^ (repetitions * totalDoublings word) * firstGap`. -/
theorem repeatedFollow_nondecreasing_gaps
    {word : LimbWord} {startNode firstNode : Nat}
    (hFirst : repeatedFollow word startNode 1 = some firstNode)
    (hUp : startNode ≤ firstNode)
    (hRepeat : repeatsWordForever word startNode) :
    ∀ repetitions,
      ∃ node nextNode,
        repeatedFollow word startNode repetitions = some node ∧
        repeatedFollow word startNode (repetitions + 1) = some nextNode ∧
        node ≤ nextNode ∧
        3 ^ (repetitions * word.length) * (nextNode - node) =
          2 ^ (repetitions * totalDoublings word) * (firstNode - startNode) := by
  intro repetitions
  induction repetitions with
  | zero =>
    refine ⟨startNode, firstNode, repeatedFollow_zero word startNode, hFirst, hUp, ?_⟩
    simp
  | succ repetitions ih =>
    rcases ih with ⟨node, nextNode, hNode, hNext, hLe, hGap⟩
    rcases hRepeat (repetitions + 2) with ⟨laterNode, hLater⟩
    have hStepNow : followWord word node = some nextNode :=
      repeatedFollow_step hNode hNext
    have hStepNext : followWord word nextNode = some laterNode :=
      repeatedFollow_step hNext hLater
    have hDiff := followWord_diff_equation word hStepNow hStepNext hLe
    refine ⟨nextNode, laterNode, hNext, hLater, hDiff.1, ?_⟩
    have hLenSucc :
        (repetitions + 1) * word.length = repetitions * word.length + word.length :=
      Nat.succ_mul repetitions word.length
    have hDoubSucc :
        (repetitions + 1) * totalDoublings word =
          repetitions * totalDoublings word + totalDoublings word :=
      Nat.succ_mul repetitions (totalDoublings word)
    calc
      3 ^ ((repetitions + 1) * word.length) * (laterNode - nextNode)
          = 3 ^ (repetitions * word.length + word.length) * (laterNode - nextNode) := by
            rw [hLenSucc]
      _ = 3 ^ (repetitions * word.length) * (3 ^ word.length * (laterNode - nextNode)) := by
            rw [Nat.pow_add]
            ac_rfl
      _ = 3 ^ (repetitions * word.length) *
            (2 ^ totalDoublings word * (nextNode - node)) := by
            rw [hDiff.2]
      _ = 2 ^ totalDoublings word *
            (3 ^ (repetitions * word.length) * (nextNode - node)) := by
            ac_rfl
      _ = 2 ^ totalDoublings word *
            (2 ^ (repetitions * totalDoublings word) * (firstNode - startNode)) := by
            rw [hGap]
      _ = 2 ^ (repetitions * totalDoublings word + totalDoublings word) *
            (firstNode - startNode) := by
            rw [Nat.pow_add]
            ac_rfl
      _ = 2 ^ ((repetitions + 1) * totalDoublings word) * (firstNode - startNode) := by
            rw [hDoubSucc]

/-- Nonincreasing repeated applications stay nonincreasing, with the same gap scaling. -/
theorem repeatedFollow_nonincreasing_gaps
    {word : LimbWord} {startNode firstNode : Nat}
    (hFirst : repeatedFollow word startNode 1 = some firstNode)
    (hDown : firstNode ≤ startNode)
    (hRepeat : repeatsWordForever word startNode) :
    ∀ repetitions,
      ∃ node nextNode,
        repeatedFollow word startNode repetitions = some node ∧
        repeatedFollow word startNode (repetitions + 1) = some nextNode ∧
        nextNode ≤ node ∧
        3 ^ (repetitions * word.length) * (node - nextNode) =
          2 ^ (repetitions * totalDoublings word) * (startNode - firstNode) := by
  intro repetitions
  induction repetitions with
  | zero =>
    refine ⟨startNode, firstNode, repeatedFollow_zero word startNode, hFirst, hDown, ?_⟩
    simp
  | succ repetitions ih =>
    rcases ih with ⟨node, nextNode, hNode, hNext, hLe, hGap⟩
    rcases hRepeat (repetitions + 2) with ⟨laterNode, hLater⟩
    have hStepNow : followWord word node = some nextNode :=
      repeatedFollow_step hNode hNext
    have hStepNext : followWord word nextNode = some laterNode :=
      repeatedFollow_step hNext hLater
    have hDiff := followWord_diff_equation word hStepNext hStepNow hLe
    refine ⟨nextNode, laterNode, hNext, hLater, hDiff.1, ?_⟩
    have hLenSucc :
        (repetitions + 1) * word.length = repetitions * word.length + word.length :=
      Nat.succ_mul repetitions word.length
    have hDoubSucc :
        (repetitions + 1) * totalDoublings word =
          repetitions * totalDoublings word + totalDoublings word :=
      Nat.succ_mul repetitions (totalDoublings word)
    calc
      3 ^ ((repetitions + 1) * word.length) * (nextNode - laterNode)
          = 3 ^ (repetitions * word.length + word.length) * (nextNode - laterNode) := by
            rw [hLenSucc]
      _ = 3 ^ (repetitions * word.length) * (3 ^ word.length * (nextNode - laterNode)) := by
            rw [Nat.pow_add]
            ac_rfl
      _ = 3 ^ (repetitions * word.length) *
            (2 ^ totalDoublings word * (node - nextNode)) := by
            rw [hDiff.2]
      _ = 2 ^ totalDoublings word *
            (3 ^ (repetitions * word.length) * (node - nextNode)) := by
            ac_rfl
      _ = 2 ^ totalDoublings word *
            (2 ^ (repetitions * totalDoublings word) * (startNode - firstNode)) := by
            rw [hGap]
      _ = 2 ^ (repetitions * totalDoublings word + totalDoublings word) *
            (startNode - firstNode) := by
            rw [Nat.pow_add]
            ac_rfl
      _ = 2 ^ ((repetitions + 1) * totalDoublings word) * (startNode - firstNode) := by
            rw [hDoubSucc]

theorem first_gap_dvd_of_scaled_gap
    {word : LimbWord} {repetitions firstGap scaledGap : Nat}
    (hLen : word.length ≥ 1)
    (hEq : 3 ^ (repetitions * word.length) * scaledGap =
      2 ^ (repetitions * totalDoublings word) * firstGap) :
    3 ^ repetitions ∣ firstGap := by
  have hDvdPow : 3 ^ (repetitions * word.length) ∣ firstGap :=
    pow_three_dvd_of_mul_eq_pow_two_mul
      (repetitions * word.length)
      (repetitions * totalDoublings word)
      scaledGap
      firstGap
      hEq
  have hSmall : repetitions ≤ repetitions * word.length :=
    three_pow_le_three_pow_mul_length hLen
  have hDvdSmall : 3 ^ repetitions ∣ 3 ^ (repetitions * word.length) := by
    refine ⟨3 ^ (repetitions * word.length - repetitions), ?_⟩
    have hSum : repetitions + (repetitions * word.length - repetitions) =
        repetitions * word.length :=
      Nat.add_sub_of_le hSmall
    calc
      3 ^ (repetitions * word.length)
          = 3 ^ (repetitions + (repetitions * word.length - repetitions)) := by
            rw [hSum]
      _ = 3 ^ repetitions * 3 ^ (repetitions * word.length - repetitions) :=
            Nat.pow_add 3 repetitions (repetitions * word.length - repetitions)
  exact Nat.dvd_trans hDvdSmall hDvdPow

/-- If a non-empty word can be repeated forever from `startNode`, then the word
returns `startNode` to itself. The orbit is pinned: it cannot climb or drift. -/
theorem repeating_word_forces_fixed_point
    {word : LimbWord} {startNode : Nat}
    (hLen : word.length ≥ 1)
    (hRepeat : repeatsWordForever word startNode) :
    followWord word startNode = some startNode := by
  rcases hRepeat 1 with ⟨firstNode, hFirst⟩
  have hFollow : followWord word startNode = some firstNode :=
    repeatedFollow_step (repeatedFollow_zero word startNode) hFirst
  have hSame : firstNode = startNode := by
    rcases Nat.le_total startNode firstNode with hUp | hDown
    · have hEvery : ∀ repetitions, 3 ^ repetitions ∣ (firstNode - startNode) := by
        intro repetitions
        rcases repeatedFollow_nondecreasing_gaps hFirst hUp hRepeat repetitions with
          ⟨_node, _nextNode, _hNode, _hNext, _hLe, hGap⟩
        exact first_gap_dvd_of_scaled_gap hLen hGap
      have hGapZero : firstNode - startNode = 0 :=
        eq_zero_of_every_three_pow_dvd hEvery
      omega
    · have hEvery : ∀ repetitions, 3 ^ repetitions ∣ (startNode - firstNode) := by
        intro repetitions
        rcases repeatedFollow_nonincreasing_gaps hFirst hDown hRepeat repetitions with
          ⟨_node, _nextNode, _hNode, _hNext, _hLe, hGap⟩
        exact first_gap_dvd_of_scaled_gap hLen hGap
      have hGapZero : startNode - firstNode = 0 :=
        eq_zero_of_every_three_pow_dvd hEvery
      omega
  rw [hSame] at hFollow
  exact hFollow

/-- A non-empty word whose doubling factor does not exceed its tripling factor
cannot be repeated forever from any starting node. -/
theorem no_repeating_shrinking_or_neutral_word
    {word : LimbWord} {startNode : Nat}
    (hLen : word.length ≥ 1)
    (hShrink : 2 ^ totalDoublings word ≤ 3 ^ word.length)
    (hRepeat : repeatsWordForever word startNode) :
    False := by
  have hFixed := repeating_word_forces_fixed_point hLen hRepeat
  have hEq := followWord_exact_linear_equation word hFixed
  have hOffset : wordOffset word > 0 := wordOffset_pos_of_nonempty hLen
  have hMul : 2 ^ totalDoublings word * startNode ≤ 3 ^ word.length * startNode :=
    Nat.mul_le_mul_right startNode hShrink
  omega

/-- Node reached by following `prefixWord` and then repeating `periodWord`. -/
def prefixThenRepeatedFollow
    (prefixWord periodWord : LimbWord) (startNode : Nat) (repetitions : Nat) : Option Nat :=
  (followWord prefixWord startNode).bind (fun prefixEnd =>
    repeatedFollow periodWord prefixEnd repetitions)

/-- After `prefixWord`, `periodWord` can be repeated validly for every repetition count. -/
def eventuallyRepeatsWordForever
    (prefixWord periodWord : LimbWord) (startNode : Nat) : Prop :=
  ∃ prefixEnd,
    followWord prefixWord startNode = some prefixEnd ∧
    repeatsWordForever periodWord prefixEnd

/-- An eventually periodic limb is pinned at the node reached by its prefix:
that node is a fixed point of the repeated period word. -/
theorem eventually_periodic_limb_forces_fixed_point
    {prefixWord periodWord : LimbWord} {startNode prefixEnd : Nat}
    (hLen : periodWord.length ≥ 1)
    (_hPrefix : followWord prefixWord startNode = some prefixEnd)
    (hRepeat : repeatsWordForever periodWord prefixEnd) :
    followWord periodWord prefixEnd = some prefixEnd :=
  repeating_word_forces_fixed_point hLen hRepeat

/-- After any finite prefix, a non-empty period word whose doubling factor does
not exceed its tripling factor cannot be repeated forever. -/
theorem no_eventually_periodic_shrinking_limb
    {prefixWord periodWord : LimbWord} {startNode prefixEnd : Nat}
    (hLen : periodWord.length ≥ 1)
    (hShrink : 2 ^ totalDoublings periodWord ≤ 3 ^ periodWord.length)
    (_hPrefix : followWord prefixWord startNode = some prefixEnd)
    (hRepeat : repeatsWordForever periodWord prefixEnd) :
    False :=
  no_repeating_shrinking_or_neutral_word hLen hShrink hRepeat

end LeanStructural
