import Branching
import Rulers
import Vines
import LimbWords
import BearerRule
import Spacing

/-!
# NoSingleLimbLoop: Unconditional Single-Limb Closures and Goldie's `CopyRowNeSelf` Obstruction

Pure `Nat` formalization aligned to Goldie's source of truth:

## Closed Unconditionally Here
1. Single-step & pure-run non-loops: `shortShoot_no_self_loop`, `longShoot_no_self_loop`,
   `pureShortRun_no_loop`, `pureLongRun_no_loop`, `seed_no_direct_return`.
2. Shape-elimination non-self-grafting (zero size comparisons):
   - `pureRed_never_selfGrafts` (`R^length`)
   - `twoOrMoreRedThenGreen_never_selfGrafts` (`R_k G_m`, `k ≥ 2`)
3. **All-length Case A (`G^length`)** (`caseA_never_selfGrafts`): proved purely from
   `longShootRaw_gt` (zero 2-vs-3 power comparisons!).
4. **All-length Case B (`RG^g`)** (`caseB_never_selfGrafts`): proved purely from
   `n₁ = (2E₀ - 1)/3` and `longShootRaw_gt` (zero 2-vs-3 power comparisons!).
5. **All-length Case C (`GR^r`)** (`caseC_never_selfGrafts`): uses the exact identity
   `3^(r+1) * (finalVine + 1) = 2^(r+1) * (2*E₀ + 1)`, closing `r = 1..4` by exact linear
   arithmetic and `r ≥ 5` by `2^(r+4) < 3^(r+1)` (matching Goldie's `copyStep < hitPeriod` flip
   at `GR₅`).

## Exact Remaining Open Obstruction (Unbounded 3+-Segment Positive Mixed Words)
- `CopyRowNeSelf firstSeed len bearerAtRow`:
  `∀ q : Nat, sprout (bearerAtRow q) ≠ seedAtRow firstSeed len q`
  (equivalently `copyRow ≠ q` at every hit row).
- Under `CopyRowNeSelf`, `no_selfGrafting_of_CopyRowNeSelf` closes cleanly (axiom-free).
-/

namespace LeanStructural

private theorem replicate_succ_append (n : Nat) (x : SegmentStep) :
    List.replicate (n + 1) x = List.replicate n x ++ [x] := by
  induction n with
  | zero => rfl
  | succ k ih =>
    calc List.replicate (k + 2) x
      _ = x :: List.replicate (k + 1) x := List.replicate_succ
      _ = x :: (List.replicate k x ++ [x]) := by rw [ih]
      _ = (x :: List.replicate k x) ++ [x] := rfl
      _ = List.replicate (k + 1) x ++ [x] := by rw [← List.replicate_succ]

/-- No single short shoot can be a self-loop. -/
theorem shortShoot_no_self_loop (node : Nat) :
    shortShoot node ≠ some node := by
  intro h
  rw [shortShoot_some_iff] at h
  have hLt := shortShootRaw_lt h.1
  omega

/-- No single long shoot can be a self-loop. -/
theorem longShoot_no_self_loop (node : Nat) :
    longShoot node ≠ some node := by
  intro h
  rw [longShoot_some_iff] at h
  have hGt := longShootRaw_gt h.1
  omega

/-- Every non-empty pure short-shoot run strictly decreases its starting node. -/
theorem pureShortRun_strict_decrease : ∀ (steps node target : Nat),
    followWord (List.replicate (steps + 1) SegmentStep.shortStep) node = some target →
    target < node := by
  intro steps
  induction steps with
  | zero =>
    intro node target h
    simp only [Nat.zero_add, List.replicate_one, followWord, applyStep] at h
    cases hs : shortShoot node with
    | none => simp [hs] at h
    | some mid =>
      simp only [hs, Option.bind_some, Option.some.injEq] at h
      subst h
      rw [shortShoot_some_iff] at hs
      rw [hs.2]
      exact shortShootRaw_lt hs.1
  | succ s ih =>
    intro node target h
    rw [List.replicate_succ] at h
    simp only [followWord, applyStep] at h
    cases hs : shortShoot node with
    | none => simp [hs] at h
    | some mid =>
      simp only [hs, Option.bind_some] at h
      rw [shortShoot_some_iff] at hs
      have hStepLt : mid < node := by
        rw [hs.2]
        exact shortShootRaw_lt hs.1
      have hRestLt : target < mid := ih mid target h
      omega

/-- No non-empty pure short-shoot run can form a loop. -/
theorem pureShortRun_no_loop (steps node : Nat) :
    followWord (List.replicate (steps + 1) SegmentStep.shortStep) node ≠ some node := by
  intro h
  have hLt := pureShortRun_strict_decrease steps node node h
  omega

/-- Every non-empty pure long-shoot run strictly increases its starting node. -/
theorem pureLongRun_strict_increase : ∀ (steps node target : Nat),
    followWord (List.replicate (steps + 1) SegmentStep.longStep) node = some target →
    node < target := by
  intro steps
  induction steps with
  | zero =>
    intro node target h
    simp only [Nat.zero_add, List.replicate_one, followWord, applyStep] at h
    cases hs : longShoot node with
    | none => simp [hs] at h
    | some mid =>
      simp only [hs, Option.bind_some, Option.some.injEq] at h
      subst h
      rw [longShoot_some_iff] at hs
      rw [hs.2]
      exact longShootRaw_gt hs.1
  | succ s ih =>
    intro node target h
    rw [List.replicate_succ] at h
    simp only [followWord, applyStep] at h
    cases hs : longShoot node with
    | none => simp [hs] at h
    | some mid =>
      simp only [hs, Option.bind_some] at h
      rw [longShoot_some_iff] at hs
      have hStepGt : node < mid := by
        rw [hs.2]
        exact longShootRaw_gt hs.1
      have hRestGt : mid < target := ih mid target h
      omega

/-- Weak monotonicity of pure long-shoot runs (including 0 steps). -/
theorem pureLongRun_le : ∀ (steps node target : Nat),
    followWord (List.replicate steps SegmentStep.longStep) node = some target →
    node ≤ target := by
  intro steps node target h
  cases steps with
  | zero =>
    simp only [List.replicate_zero, followWord, Option.some.injEq] at h
    omega
  | succ s =>
    exact Nat.le_of_lt (pureLongRun_strict_increase s node target h)

/-- No non-empty pure long-shoot run can form a loop. -/
theorem pureLongRun_no_loop (steps node : Nat) :
    followWord (List.replicate (steps + 1) SegmentStep.longStep) node ≠ some node := by
  intro h
  have hGt := pureLongRun_strict_increase steps node node h
  omega

/-- Every non-empty limb word lands on either a red node (`% 4 = 3`) or a green node (`% 8 = 1`). -/
theorem followWord_nonempty_red_or_green : ∀ (word : LimbWord) {source target : Nat},
    word ≠ [] →
    followWord word source = some target →
    isRedNode target ∨ isGreenNode target := by
  intro word
  induction word with
  | nil =>
    intro _ _ hNe _
    exact False.elim (hNe rfl)
  | cons step rest ih =>
    intro source target _ h
    simp only [followWord] at h
    cases hs : applyStep step source with
    | none => simp [hs] at h
    | some mid =>
      simp only [hs, Option.bind_some] at h
      cases rest with
      | nil =>
        simp only [followWord, Option.some.injEq] at h
        subst h
        cases step with
        | shortStep => exact Or.inl (applyStep_short_isRedNode hs)
        | longStep => exact Or.inr (applyStep_long_isGreenNode hs).1
      | cons step2 rest2 =>
        exact ih (by simp) h

/-- Unconditional color obstruction: no non-empty limb word of any shape can map
a blue seed (`n % 8 = 5`) directly back to itself. -/
theorem seed_no_direct_return {word : LimbWord} {seed : Nat}
    (hNonEmpty : word ≠ [])
    (hSeed : isSeed seed) :
    followWord word seed ≠ some seed := by
  intro h
  have hEnd := followWord_nonempty_red_or_green word hNonEmpty h
  unfold isSeed at hSeed
  rcases hEnd with hRed | hGreen
  · unfold isRedNode at hRed; omega
  · unfold isGreenNode at hGreen; omega

/-- Distinct entry-class nodes sharing the same limb word are strictly separated on input and output. -/
theorem sameWord_distinct_entries_never_collide {word : LimbWord} {n1 n2 m1 m2 : Nat}
    (h1 : followWord word n1 = some m1)
    (h2 : followWord word n2 = some m2)
    (hEntry1 : isEntryClass n1)
    (hEntry2 : isEntryClass n2)
    (hLt : n1 < n2) :
    n1 + inputSpacing word ≤ n2 ∧ m1 + outputSpacing word ≤ m2 := by
  have hSp := same_word_forces_spacing h1 h2 hEntry1.1 hEntry2.1 hLt
  exact ⟨hSp.2.2.1, hSp.2.2.2⟩

/-- Any positive shifted same-shape copy (`copyIndex ≥ 1`) lands at a position strictly distinct
from both the original input and the original output. -/
theorem strictly_shifted_copy_never_equals_start {word : LimbWord} {entry target copyIndex : Nat}
    (h : followWord word entry = some target)
    (hCopy : copyIndex ≥ 1) :
    followWord word (entry + copyIndex * inputSpacing word) =
      some (target + copyIndex * outputSpacing word) ∧
    entry + copyIndex * inputSpacing word ≠ entry ∧
    target + copyIndex * outputSpacing word ≠ target := by
  have hShift := followWord_add_stride word copyIndex h
  have hInPos : inputSpacing word > 0 := inputSpacing_pos word
  have hOutPos : outputSpacing word > 0 := outputSpacing_pos word
  have hInMul : copyIndex * inputSpacing word ≥ 1 * inputSpacing word :=
    Nat.mul_le_mul_right _ hCopy
  have hOutMul : copyIndex * outputSpacing word ≥ 1 * outputSpacing word :=
    Nat.mul_le_mul_right _ hCopy
  exact ⟨hShift, by omega, by omega⟩

/-! ## All-Length Single-Limb Self-Grafting Closures for Cases A, B, and C -/

/-- **Case A (`G^length`) closes unconditionally for ALL `length ≥ 1`**
(pure step monotonicity, zero 2-vs-3 power comparisons). -/
theorem caseA_never_selfGrafts (len seed bearerIdx : Nat) (hLen : len ≥ 1) :
    ¬ selfGrafting (List.replicate len SegmentStep.longStep) seed bearerIdx := by
  intro hSG
  cases len with
  | zero => omega
  | succ l =>
    rw [List.replicate_succ] at hSG
    have hIdx : bearerIdx = l + 1 := by
      have h := greenFirst_unique_bearer_is_finalVineNode hSG
      simp only [List.length_cons, List.length_replicate] at h
      exact h
    rcases hSG with ⟨⟨_, finalVine, hFull, _⟩, _, bearer, hNode, hSprout⟩
    rw [hIdx] at hNode
    unfold nodeAtStep at hNode
    have hTake : (SegmentStep.longStep :: List.replicate l SegmentStep.longStep).take (l + 1) =
        SegmentStep.longStep :: List.replicate l SegmentStep.longStep := by
      exact List.take_of_length_le (by simp)
    rw [hTake, hFull] at hNode
    simp only [Option.some.injEq] at hNode
    subst hNode
    rw [← List.replicate_succ] at hFull
    have hGt : seed < finalVine := pureLongRun_strict_increase l seed finalVine hFull
    unfold sprout at hSprout
    omega

/-- **Case B (`RG^g`) closes unconditionally for ALL `g ≥ 1`**
(pure step monotonicity from `n₁ = (2*seed - 1)/3`, zero 2-vs-3 power comparisons). -/
theorem caseB_never_selfGrafts (g seed bearerIdx : Nat) (hG : g ≥ 1) :
    ¬ selfGrafting (SegmentStep.shortStep :: List.replicate g SegmentStep.longStep) seed bearerIdx := by
  intro hSG
  have hIdx : bearerIdx = g := caseB_unique_bearer_is_nodeBeforeVine hG hSG
  rcases hSG with ⟨⟨hSeed, _, _, _⟩, _, bearer, hNode, hSprout⟩
  rw [hIdx] at hNode
  unfold nodeAtStep at hNode
  cases g with
  | zero => omega
  | succ g' =>
    have hTake : (SegmentStep.shortStep :: List.replicate (g' + 1) SegmentStep.longStep).take (g' + 1) =
        SegmentStep.shortStep :: List.replicate g' SegmentStep.longStep := by
      simp [List.take_succ_cons, List.take_replicate]
    rw [hTake] at hNode
    simp only [followWord, applyStep] at hNode
    cases hs : shortShoot seed with
    | none => simp [hs] at hNode
    | some n1 =>
      simp only [hs, Option.bind_some] at hNode
      have hEq1 : 3 * n1 + 1 = 2 * seed := by
        rw [shortShoot_some_iff] at hs
        rw [hs.2]
        exact shortShootRaw_eq_exact hs.1
      have hLe : n1 ≤ bearer := pureLongRun_le g' n1 bearer hNode
      unfold isSeed at hSeed
      unfold sprout at hSprout
      omega

/-- Exact pure-`Nat` identity for Case C (`GR^r`):
`3 ^ (r + 1) * (finalVine + 1) = 2 ^ (r + 1) * (2 * seed + 1)`. -/
theorem caseC_exact_identity : ∀ (r seed finalVine : Nat),
    followWord (SegmentStep.longStep :: List.replicate r SegmentStep.shortStep) seed = some finalVine →
    3 ^ (r + 1) * (finalVine + 1) = 2 ^ (r + 1) * (2 * seed + 1) := by
  intro r
  induction r with
  | zero =>
    intro seed finalVine h
    simp only [List.replicate_zero, followWord, applyStep] at h
    cases hg : longShoot seed with
    | none => simp [hg] at h
    | some n1 =>
      simp only [hg, Option.bind_some, Option.some.injEq] at h
      subst h
      rw [longShoot_some_iff] at hg
      have hEq := longShootRaw_eq_exact hg.1
      rw [← hg.2] at hEq
      omega
  | succ r ih =>
    intro seed finalVine h
    have hSplit : SegmentStep.longStep :: List.replicate (r + 1) SegmentStep.shortStep =
        (SegmentStep.longStep :: List.replicate r SegmentStep.shortStep) ++ [SegmentStep.shortStep] := by
      rw [replicate_succ_append]
      rfl
    rw [hSplit, followWord_append] at h
    cases hp : followWord (SegmentStep.longStep :: List.replicate r SegmentStep.shortStep) seed with
    | none => rw [hp] at h; simp at h
    | some prev =>
      rw [hp] at h
      simp only [Option.bind_some, followWord, applyStep] at h
      cases hs : shortShoot prev with
      | none => rw [hs] at h; simp at h
      | some v =>
        rw [hs] at h
        simp only [Option.bind_some, Option.some.injEq] at h
        subst h
        rw [shortShoot_some_iff] at hs
        have hStepEq : 3 * (v + 1) = 2 * (prev + 1) := by
          have hRaw := shortShootRaw_eq_exact hs.1
          rw [← hs.2] at hRaw
          omega
        have hPrev := ih seed prev hp
        calc 3 ^ (r + 2) * (v + 1)
          _ = 3 ^ (r + 1) * (3 * (v + 1)) := by rw [Nat.pow_succ]; ac_rfl
          _ = 3 ^ (r + 1) * (2 * (prev + 1)) := by rw [hStepEq]
          _ = 2 * (3 ^ (r + 1) * (prev + 1)) := by ac_rfl
          _ = 2 * (2 ^ (r + 1) * (2 * seed + 1)) := by rw [hPrev]
          _ = 2 ^ (r + 2) * (2 * seed + 1) := by
            have hp2 : 2 ^ (r + 2) = 2 ^ (r + 1) * 2 := Nat.pow_succ 2 (r + 1)
            rw [hp2]; ac_rfl

/-- Elementary `Nat` induction for the `GR₅+` direction flip: `2 ^ (r + 4) < 3 ^ (r + 1)` for `r ≥ 5`. -/
theorem caseC_copyStep_lt_hitPeriod : ∀ r, r ≥ 5 → 2 ^ (r + 4) < 3 ^ (r + 1) := by
  intro r hR
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases h5 : r = 4
    · subst h5; decide
    · have hGe5 : r ≥ 5 := by omega
      have hPrev := ih hGe5
      have hPow2 : 2 ^ (r + 1 + 4) = 2 * 2 ^ (r + 4) := by
        have hEq : r + 1 + 4 = (r + 4) + 1 := by omega
        rw [hEq, Nat.pow_succ, Nat.mul_comm]
      have hPow3 : 3 ^ (r + 1 + 1) = 3 * 3 ^ (r + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hPow2, hPow3]
      omega

/-- **Case C (`GR^r`) closes for ALL `r ≥ 1`**:
- `r = 1..4`: closed by exact linear arithmetic (strictly UP, `copy q > q`).
- `r ≥ 5`: closed by `caseC_copyStep_lt_hitPeriod` (strictly DOWN, `copy q < q`). -/
theorem caseC_never_selfGrafts (r seed bearerIdx : Nat) (hR : r ≥ 1) :
    ¬ selfGrafting (SegmentStep.longStep :: List.replicate r SegmentStep.shortStep) seed bearerIdx := by
  intro hSG
  have hIdx : bearerIdx = r + 1 := by
    have h := greenFirst_unique_bearer_is_finalVineNode hSG
    simp only [List.length_cons, List.length_replicate] at h
    exact h
  rcases hSG with ⟨⟨hSeed, finalVine, hFull, _⟩, _, bearer, hNode, hSprout⟩
  rw [hIdx] at hNode
  unfold nodeAtStep at hNode
  have hTake : (SegmentStep.longStep :: List.replicate r SegmentStep.shortStep).take (r + 1) =
      SegmentStep.longStep :: List.replicate r SegmentStep.shortStep :=
    List.take_of_length_le (by simp)
  rw [hTake, hFull] at hNode
  simp only [Option.some.injEq] at hNode
  subst hNode
  have hId := caseC_exact_identity r seed finalVine hFull
  unfold sprout at hSprout
  have hMul4 : 3 ^ (r + 1) * (seed + 3) = 2 ^ (r + 4) * seed + 2 ^ (r + 3) := by
    have h4 : 4 * (finalVine + 1) = seed + 3 := by omega
    have hPow4 : 4 * 2 ^ (r + 1) = 2 ^ (r + 3) := by
      have hp1 : 2 ^ (r + 3) = 2 ^ (r + 2) * 2 := Nat.pow_succ 2 (r + 2)
      have hp2 : 2 ^ (r + 2) = 2 ^ (r + 1) * 2 := Nat.pow_succ 2 (r + 1)
      have h22 : 4 = 2 * 2 := rfl
      rw [hp1, hp2, h22]; ac_rfl
    have hPow5 : 2 * 2 ^ (r + 3) = 2 ^ (r + 4) := by
      have hp1 : 2 ^ (r + 4) = 2 ^ (r + 3) * 2 := Nat.pow_succ 2 (r + 3)
      rw [hp1, Nat.mul_comm]
    calc 3 ^ (r + 1) * (seed + 3)
      _ = 3 ^ (r + 1) * (4 * (finalVine + 1)) := by rw [← h4]
      _ = 4 * (3 ^ (r + 1) * (finalVine + 1)) := by ac_rfl
      _ = 4 * (2 ^ (r + 1) * (2 * seed + 1)) := by rw [hId]
      _ = (4 * 2 ^ (r + 1)) * (2 * seed + 1) := by ac_rfl
      _ = 2 ^ (r + 3) * (2 * seed + 1) := by rw [hPow4]
      _ = (2 * 2 ^ (r + 3)) * seed + 2 ^ (r + 3) := by
        rw [Nat.mul_add, Nat.mul_one]
        ac_rfl
      _ = 2 ^ (r + 4) * seed + 2 ^ (r + 3) := by rw [hPow5]
  by_cases hGe5 : r ≥ 5
  · have hLt := caseC_copyStep_lt_hitPeriod r hGe5
    have hSeedPos : seed ≥ 5 := by unfold isSeed at hSeed; omega
    have hTerm1 : 2 ^ (r + 4) * seed < 3 ^ (r + 1) * seed :=
      Nat.mul_lt_mul_of_pos_right hLt (by omega)
    have hTerm2 : 2 ^ (r + 3) < 3 ^ (r + 1) * 3 := by
      have hHalf : 2 ^ (r + 3) ≤ 2 ^ (r + 4) := by
        have hp1 : 2 ^ (r + 4) = 2 ^ (r + 3) * 2 := Nat.pow_succ 2 (r + 3)
        rw [hp1]; omega
      omega
    rw [Nat.mul_add] at hMul4
    omega
  · -- r ∈ {1, 2, 3, 4}: exact linear arithmetic
    have hCases : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases hCases with rfl | rfl | rfl | rfl <;> omega

/-! ## Goldie's Exact Remaining Single-Limb Open Obstruction (`CopyRowNeSelf`) -/

/-- **Goldie's exact remaining single-limb open obstruction** for an admissible unbounded
3+-segment positive mixed word on its sole surviving bearer lane:
for every row `q : Nat`, the surviving bearer's sprout never equals the starting seed at
that same row (`copyRow ≠ q`, equivalently `4 * bearerAtRow q + 1 ≠ seedAtRow firstSeed len q`). -/
def CopyRowNeSelf (firstSeed len : Nat) (bearerAtRow : Nat → Nat) : Prop :=
  ∀ q : Nat, sprout (bearerAtRow q) ≠ seedAtRow firstSeed len q

/-- Main conditional single-limb theorem (axiom-free):
for any admissible limb word whose unique surviving bearer at row `q` is `bearerAtRow q`,
Goldie's `CopyRowNeSelf` hypothesis rules out single-limb self-grafting at every row `q : Nat`. -/
theorem no_selfGrafting_of_CopyRowNeSelf
    {word : LimbWord} {firstSeed uniqueBearerIdx : Nat} {bearerAtRow : Nat → Nat}
    (hUnique : ∀ q bearerIdx,
      selfGrafting word (seedAtRow firstSeed word.length q) bearerIdx →
      bearerIdx = uniqueBearerIdx)
    (hBearerNode : ∀ q,
      nodeAtStep word (seedAtRow firstSeed word.length q) uniqueBearerIdx = some (bearerAtRow q))
    (hNoSelf : CopyRowNeSelf firstSeed word.length bearerAtRow) :
    ∀ q bearerIdx, ¬ selfGrafting word (seedAtRow firstSeed word.length q) bearerIdx := by
  intro q bearerIdx hSG
  have hIdx := hUnique q bearerIdx hSG
  rcases hSG with ⟨_, _, bearer, hNode, hSprout⟩
  rw [hIdx, hBearerNode q] at hNode
  cases hNode
  exact hNoSelf q hSprout

end LeanStructural
