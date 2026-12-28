import Branching
import Vines

/-!
# LimbWords: Limbs, Segments, Joints, and Self-Grafting

Pure `Nat` formalization aligned to Goldie's glossary:
- `SegmentStep` (`shortStep` = short shoot / spur `R`, `longStep` = long shoot / runner `G`)
- `LimbWord := List SegmentStep`
- `doublingCost` (1 for 1-doubling short shoot, 2 for 2-doubling long shoot) and `totalDoublings`
- `applyStep`, `followWord`, `nodeAtStep`
- `followLimbToVine`: full limb from a blue seed (`5 mod 8`) to its `finalVineNode` (`3 ∣ n`)
- `selfGrafting`: a limb whose bearer at step `bearerIdx` feeds its own starting seed
  (`sprout bearer = seed`)
- Alternating segment grouping (`RunBlock`, `groupIntoRunBlocks`, `expandRunBlocks`)
-/

namespace LeanStructural

/-- A single forward leader step along a limb. -/
inductive SegmentStep where
  | shortStep
  | longStep
  deriving DecidableEq, Repr

/-- A limb word is a finite sequence of short-shoot (`R`) and long-shoot (`G`) steps. -/
abbrev LimbWord := List SegmentStep

/-- Number of doublings in a single step: 1 for a short shoot, 2 for a long shoot. -/
def doublingCost : SegmentStep → Nat
  | SegmentStep.shortStep => 1
  | SegmentStep.longStep => 2

/-- Total doublings accumulated across a limb word. -/
def totalDoublings : LimbWord → Nat
  | [] => 0
  | step :: rest => doublingCost step + totalDoublings rest

/-- Apply a single checked shoot step on pure `Nat`. -/
def applyStep : SegmentStep → Nat → Option Nat
  | SegmentStep.shortStep, node => shortShoot node
  | SegmentStep.longStep, node => longShoot node

/-- Follow an entire limb word step-by-step from a starting natural number. -/
def followWord : LimbWord → Nat → Option Nat
  | [], node => some node
  | step :: rest, node => (applyStep step node).bind (followWord rest)

/-- Node reached along `word` after `stepIdx` steps from `seed`. -/
def nodeAtStep (word : LimbWord) (seed stepIdx : Nat) : Option Nat :=
  followWord (word.take stepIdx) seed

/-- A positive entry `4 * t + 1 ≥ 5` matches a limb word if following the word succeeds
and lands on a positive odd node. -/
def startMatchesWord (word : LimbWord) (entry : Nat) : Prop :=
  isEntryClass entry ∧ ∃ target, followWord word entry = some target ∧ isOdd target ∧ target ≥ 1

/-- A full limb from a blue seed (`5 mod 8`) following `word` and terminating at a vine (`V`). -/
def followLimbToVine (word : LimbWord) (seed : Nat) : Prop :=
  isSeed seed ∧ ∃ finalVineNode, followWord word seed = some finalVineNode ∧ isVine finalVineNode

/-- Self-grafting: a full limb from `seed` to its final vine node where the node at
`bearerIdx ≤ word.length` is a bearer whose sprout `4 * bearer + 1` equals `seed`. -/
def selfGrafting (word : LimbWord) (seed bearerIdx : Nat) : Prop :=
  followLimbToVine word seed ∧
  bearerIdx ≤ word.length ∧
  ∃ bearer, nodeAtStep word seed bearerIdx = some bearer ∧ sprout bearer = seed

/-- A maximal consecutive segment of identical steps (short shoots or long shoots). -/
structure RunBlock where
  stepKind : SegmentStep
  runLength : Nat
  deriving DecidableEq, Repr

/-- Group a limb word into alternating maximal segments. -/
def groupIntoRunBlocks : LimbWord → List RunBlock
  | [] => []
  | step :: rest =>
    match groupIntoRunBlocks rest with
    | [] => [⟨step, 1⟩]
    | blk :: tail =>
      if blk.stepKind = step then
        ⟨step, blk.runLength + 1⟩ :: tail
      else
        ⟨step, 1⟩ :: blk :: tail

/-- Expand a list of segments back into a flat limb word. -/
def expandRunBlocks : List RunBlock → LimbWord
  | [] => []
  | blk :: rest => List.replicate blk.runLength blk.stepKind ++ expandRunBlocks rest

theorem expandRunBlocks_groupIntoRunBlocks (word : LimbWord) :
    expandRunBlocks (groupIntoRunBlocks word) = word := by
  induction word with
  | nil => rfl
  | cons step rest ih =>
    simp only [groupIntoRunBlocks]
    cases hGrp : groupIntoRunBlocks rest with
    | nil =>
      rw [hGrp] at ih
      simp [expandRunBlocks] at ih
      subst ih
      rfl
    | cons blk tail =>
      rw [hGrp] at ih
      by_cases hEq : blk.stepKind = step
      · simp only [hEq, ↓reduceIte, expandRunBlocks]
        rw [← hEq]
        simp only [List.replicate_succ, List.cons_append]
        simp only [expandRunBlocks] at ih
        rw [ih]
      · simp only [hEq, ↓reduceIte, expandRunBlocks]
        simp only [List.replicate_one, List.singleton_append]
        simp only [expandRunBlocks] at ih
        rw [ih]

theorem totalDoublings_append (word1 word2 : LimbWord) :
    totalDoublings (word1 ++ word2) = totalDoublings word1 + totalDoublings word2 := by
  induction word1 with
  | nil => simp [totalDoublings]
  | cons step rest ih =>
    simp only [List.cons_append, totalDoublings, ih, Nat.add_assoc]

theorem followWord_append (word1 word2 : LimbWord) (node : Nat) :
    followWord (word1 ++ word2) node = (followWord word1 node).bind (followWord word2) := by
  induction word1 generalizing node with
  | nil => simp [followWord]
  | cons step rest ih =>
    simp only [List.cons_append, followWord]
    cases applyStep step node with
    | none => rfl
    | some mid => exact ih mid

theorem applyStep_exact_equation {step : SegmentStep} {source target : Nat}
    (h : applyStep step source = some target) :
    3 * target + 1 = 2 ^ doublingCost step * source := by
  cases step with
  | shortStep =>
    simp only [applyStep, shortShoot_some_iff] at h
    rcases h with ⟨hSrc, rfl⟩
    simp only [doublingCost, Nat.pow_one]
    exact shortShootRaw_eq_exact hSrc
  | longStep =>
    simp only [applyStep, longShoot_some_iff] at h
    rcases h with ⟨hSrc, rfl⟩
    simp only [doublingCost]
    exact longShootRaw_eq_exact hSrc

theorem applyStep_short_isRedNode {source target : Nat}
    (h : applyStep SegmentStep.shortStep source = some target) :
    isRedNode target := by
  simp only [applyStep, shortShoot_some_iff] at h
  rcases h with ⟨hSrc, rfl⟩
  exact shortShootRaw_isRedNode hSrc

theorem applyStep_long_isGreenNode {source target : Nat}
    (h : applyStep SegmentStep.longStep source = some target) :
    isGreenNode target ∧ target ≥ 9 := by
  simp only [applyStep, longShoot_some_iff] at h
  rcases h with ⟨hSrc, rfl⟩
  exact longShootRaw_isGreenNode hSrc

theorem applyStep_output_odd_pos {step : SegmentStep} {source target : Nat}
    (h : applyStep step source = some target) :
    isOdd target ∧ target ≥ 1 := by
  cases step with
  | shortStep =>
    have hRed : isRedNode target := applyStep_short_isRedNode h
    have hOdd : isOdd target := redNode_isOdd hRed
    unfold isRedNode at hRed
    exact ⟨hOdd, by omega⟩
  | longStep =>
    have hGreen := applyStep_long_isGreenNode h
    exact ⟨greenNode_isOdd hGreen.1, by omega⟩

theorem followWord_output_odd_pos {word : LimbWord} {source target : Nat}
    (hOdd : isOdd source) (hPos : source ≥ 1) (h : followWord word source = some target) :
    isOdd target ∧ target ≥ 1 := by
  induction word generalizing source with
  | nil =>
    simp only [followWord, Option.some.injEq] at h
    subst h
    exact ⟨hOdd, hPos⟩
  | cons step rest ih =>
    simp only [followWord] at h
    cases hStep : applyStep step source with
    | none => simp [hStep] at h
    | some mid =>
      simp [hStep] at h
      have hMid := applyStep_output_odd_pos hStep
      exact ih hMid.1 hMid.2 h

theorem applyStep_not_vine {step : SegmentStep} {source target : Nat}
    (h : applyStep step source = some target) :
    ¬ isVine source := by
  intro hVine
  cases step with
  | shortStep =>
    have hNone := vine_no_shortShoot hVine
    simp [applyStep, hNone] at h
  | longStep =>
    have hNone := vine_no_longShoot hVine
    simp [applyStep, hNone] at h

/-- No internal node along a valid limb word can be a vine. -/
theorem followWord_no_internal_vine {word1 word2 : LimbWord} {step : SegmentStep}
    {source mid target : Nat}
    (hPrefix : followWord word1 source = some mid)
    (hFull : followWord (word1 ++ step :: word2) source = some target) :
    ¬ isVine mid := by
  rw [followWord_append, hPrefix] at hFull
  simp only [Option.bind_some, followWord] at hFull
  cases hStep : applyStep step mid with
  | none => simp [hStep] at hFull
  | some next => exact applyStep_not_vine hStep

/-- Deterministic outgoing step: a node cannot take both a short shoot and a long shoot. -/
theorem applyStep_short_long_disjoint {node target1 target2 : Nat}
    (hShort : applyStep SegmentStep.shortStep node = some target1)
    (hLong : applyStep SegmentStep.longStep node = some target2) :
    False := by
  simp only [applyStep, shortShoot_some_iff] at hShort
  simp only [applyStep, longShoot_some_iff] at hLong
  unfold isShortShootSource at hShort
  unfold isLongShootSource at hLong
  omega

end LeanStructural
