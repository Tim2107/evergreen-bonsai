import Branching
import Rulers
import Vines
import LimbWords
import BearerRule

/-!
# Spacing: Blue-Seed Lanes, `copyRow`, 3-Adic Draining, and Verified Hit Tables

Pure `Nat` formalization aligned to Goldie's `copy q` lane framing:
- `inputSpacing word = 4 * 3 ^ word.length` and `outputSpacing word = 2 ^ (totalDoublings word + 2)`
- Goldie's blue-seed lane: `seedLanePeriod len = 8 * 3 ^ (len + 1)`,
  `seedAtRow firstSeed len q = firstSeed + q * seedLanePeriod len`
- `followLimbToVine_add_lane`: every blue seed on the lane produces the exact same limb word
  terminating at a vine
- `isHitRow` and `copyRow`: exact row index where `sprout (bearerAtQ)` lands back on the lane
- General **3-adic draining theorem** (`threeAdic_draining_no_infinite_hit_chain`):
  non-constant chains of repeated same-shape hits terminate because each hop drains factors of 3
- Concrete verified hit tables matching Goldie's source of truth for:
  - Case A (`G`–`G₅`)
  - Case B (`RG`–`RG₅`)
  - Case C (`GR`–`GR₈`, including the `GR₅` direction flip from up to down)
- Concrete verified local bearer traces for `RRGR` (`E₀ = 557`) and `RRGRGR` (`E₀ = 16,757`)
-/

namespace LeanStructural

/-- Exact computable input spacing period for entry-class nodes (`n % 4 = 1`) sharing `word`. -/
def inputSpacing (word : LimbWord) : Nat :=
  4 * 3 ^ word.length

/-- Exact computable output spacing period corresponding to `inputSpacing word`. -/
def outputSpacing (word : LimbWord) : Nat :=
  2 ^ (totalDoublings word + 2)

/-- Goldie's blue-seed lane period for a limb word of `len` steps ending at a vine `V`:
`seedLanePeriod len = 8 * 3 ^ (len + 1)`. -/
def seedLanePeriod (len : Nat) : Nat :=
  8 * 3 ^ (len + 1)

/-- Blue seed at row `q` along a lane starting at `firstSeed`. -/
def seedAtRow (firstSeed len q : Nat) : Nat :=
  firstSeed + q * seedLanePeriod len

/-- A row `q` with surviving bearer `bearerAtQ` is a **hit row** when its sprout
`4 * bearerAtQ + 1` lands back on the same blue-seed lane `firstSeed + copyRow * seedLanePeriod len`. -/
def isHitRow (firstSeed len bearerAtQ : Nat) : Prop :=
  sprout bearerAtQ ≥ firstSeed ∧ (sprout bearerAtQ - firstSeed) % seedLanePeriod len = 0

/-- Row index `copy q` of the matching blue-seed copy where `sprout bearerAtQ` lands. -/
def copyRow (firstSeed len bearerAtQ : Nat) : Nat :=
  (sprout bearerAtQ - firstSeed) / seedLanePeriod len

theorem inputSpacing_pos (word : LimbWord) : inputSpacing word > 0 := by
  unfold inputSpacing
  have h3 : 3 ^ word.length > 0 := Nat.pow_pos (by decide : 0 < 3)
  omega

theorem outputSpacing_pos (word : LimbWord) : outputSpacing word > 0 := by
  unfold outputSpacing
  exact Nat.pow_pos (by decide : 0 < 2)

theorem seedLanePeriod_pos (len : Nat) : seedLanePeriod len > 0 := by
  unfold seedLanePeriod
  have h3 : 3 ^ (len + 1) > 0 := Nat.pow_pos (by decide : 0 < 3)
  omega

/-- At any hit row, `sprout bearerAtQ` equals `seedAtRow firstSeed len (copyRow firstSeed len bearerAtQ)`. -/
theorem hitRow_lands_on_seedAtRow {firstSeed len bearerAtQ : Nat}
    (hHit : isHitRow firstSeed len bearerAtQ) :
    sprout bearerAtQ = seedAtRow firstSeed len (copyRow firstSeed len bearerAtQ) := by
  rcases hHit with ⟨hGe, hMod⟩
  unfold seedAtRow copyRow
  have hDiv : (sprout bearerAtQ - firstSeed) / seedLanePeriod len * seedLanePeriod len =
      sprout bearerAtQ - firstSeed := by
    have h1 := Nat.div_add_mod (sprout bearerAtQ - firstSeed) (seedLanePeriod len)
    rw [hMod, Nat.add_zero, Nat.mul_comm] at h1
    exact h1
  omega

/-- At any hit row, `copyRow ≠ q` holds iff `sprout bearerAtQ ≠ seedAtRow firstSeed len q`. -/
theorem copyRow_ne_self_iff_sprout_ne_seed {firstSeed len q bearerAtQ : Nat}
    (hHit : isHitRow firstSeed len bearerAtQ) :
    copyRow firstSeed len bearerAtQ ≠ q ↔ sprout bearerAtQ ≠ seedAtRow firstSeed len q := by
  have hLand := hitRow_lands_on_seedAtRow hHit
  have hPerPos : seedLanePeriod len > 0 := seedLanePeriod_pos len
  constructor
  · intro hNe hEq
    rw [hLand] at hEq
    unfold seedAtRow at hEq
    have hMul : copyRow firstSeed len bearerAtQ * seedLanePeriod len = q * seedLanePeriod len := by omega
    exact hNe (Nat.eq_of_mul_eq_mul_right hPerPos hMul)
  · intro hNe hEq
    apply hNe
    rw [hLand, hEq]

/-! ## Elementary Pure-`Nat` Divisibility Helpers -/

theorem pow_two_not_dvd_three (exp : Nat) : 2 ^ exp % 3 ≠ 0 := by
  induction exp with
  | zero => decide
  | succ e ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    omega

theorem pow_three_odd (exp : Nat) : 3 ^ exp % 2 = 1 := by
  induction exp with
  | zero => decide
  | succ e ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]

theorem pow_three_mod_four (exp : Nat) : 3 ^ exp % 4 = 1 ∨ 3 ^ exp % 4 = 3 := by
  induction exp with
  | zero => left; decide
  | succ e ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    rcases ih with h1 | h3
    · right; rw [h1]
    · left; rw [h3]

/-- Pure `Nat` cancellation: if `3 ^ L * b = 2 ^ D * d`, then `3 ^ L ∣ d`. -/
theorem pow_three_dvd_of_mul_eq_pow_two_mul : ∀ (len doublings b d : Nat),
    3 ^ len * b = 2 ^ doublings * d → 3 ^ len ∣ d := by
  intro len
  induction len with
  | zero =>
    intro doublings b d _
    simp
  | succ l ih =>
    intro doublings b d hEq
    have hPowNotDiv : 2 ^ doublings % 3 ≠ 0 := pow_two_not_dvd_three doublings
    have hProdMod : (2 ^ doublings * d) % 3 = 0 := by
      have hLhs : (3 ^ (l + 1) * b) % 3 = 0 := by
        rw [Nat.pow_succ]
        have hRearr : 3 ^ l * 3 * b = 3 * (3 ^ l * b) := by ac_rfl
        rw [hRearr]
        omega
      rw [← hEq]
      exact hLhs
    have hDMod : d % 3 = 0 := by
      rw [Nat.mul_mod] at hProdMod
      have h2m : 2 ^ doublings % 3 = 1 ∨ 2 ^ doublings % 3 = 2 := by omega
      rcases h2m with h1 | h2
      · rw [h1] at hProdMod; omega
      · rw [h2] at hProdMod; omega
    have hDEq : d = 3 * (d / 3) := by omega
    have hCancel : 3 ^ l * b = 2 ^ doublings * (d / 3) := by
      have hMul : 3 * (3 ^ l * b) = 3 * (2 ^ doublings * (d / 3)) := by
        calc 3 * (3 ^ l * b) = 3 ^ (l + 1) * b := by rw [Nat.pow_succ]; ac_rfl
          _ = 2 ^ doublings * d := hEq
          _ = 2 ^ doublings * (3 * (d / 3)) := by rw [← hDEq]
          _ = 3 * (2 ^ doublings * (d / 3)) := by ac_rfl
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hMul
    rcases ih doublings b (d / 3) hCancel with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    calc d = 3 * (d / 3) := hDEq
      _ = 3 * (3 ^ l * q) := by rw [hq]
      _ = 3 ^ (l + 1) * q := by rw [Nat.pow_succ]; ac_rfl

/-- Pure `Nat` combination: if `4 ∣ d` and `3 ^ L ∣ d`, then `4 * 3 ^ L ∣ d`. -/
theorem four_mul_pow_three_dvd {len d : Nat} (h4 : 4 ∣ d) (h3 : 3 ^ len ∣ d) :
    4 * 3 ^ len ∣ d := by
  rcases h3 with ⟨q, rfl⟩
  have hMod4 : (3 ^ len * q) % 4 = 0 := by
    rcases h4 with ⟨r, hr⟩
    rw [hr]
    omega
  have hQMod4 : q % 4 = 0 := by
    rw [Nat.mul_mod] at hMod4
    rcases pow_three_mod_four len with h1 | h3
    · rw [h1] at hMod4; omega
    · rw [h3] at hMod4; omega
  refine ⟨q / 4, ?_⟩
  have hQEq : q = 4 * (q / 4) := by omega
  calc 3 ^ len * q = 3 ^ len * (4 * (q / 4)) := by rw [← hQEq]
    _ = 4 * 3 ^ len * (q / 4) := by ac_rfl

/-! ## Step Monotonicity, Difference Identity, and Lane Shift Invariance -/

theorem applyStep_diff_equation {step : SegmentStep} {n1 n2 m1 m2 : Nat}
    (h1 : applyStep step n1 = some m1)
    (h2 : applyStep step n2 = some m2)
    (hLe : n1 ≤ n2) :
    m1 ≤ m2 ∧ 3 * (m2 - m1) = 2 ^ doublingCost step * (n2 - n1) := by
  have heq1 := applyStep_exact_equation h1
  have heq2 := applyStep_exact_equation h2
  have hMulLe : 2 ^ doublingCost step * n1 ≤ 2 ^ doublingCost step * n2 :=
    Nat.mul_le_mul_left _ hLe
  have hMLe : m1 ≤ m2 := by omega
  refine ⟨hMLe, ?_⟩
  have hDist : 2 ^ doublingCost step * (n2 - n1) =
      2 ^ doublingCost step * n2 - 2 ^ doublingCost step * n1 :=
    Nat.mul_sub_left_distrib _ _ _
  rw [hDist]
  omega

/-- Exact pure-`Nat` difference identity across any limb word `word`:
`3 ^ word.length * (m2 - m1) = 2 ^ totalDoublings word * (n2 - n1)`. -/
theorem followWord_diff_equation : ∀ (word : LimbWord) {n1 n2 m1 m2 : Nat},
    followWord word n1 = some m1 →
    followWord word n2 = some m2 →
    n1 ≤ n2 →
    m1 ≤ m2 ∧ 3 ^ word.length * (m2 - m1) = 2 ^ totalDoublings word * (n2 - n1) := by
  intro word
  induction word with
  | nil =>
    intro n1 n2 m1 m2 h1 h2 hLe
    simp only [followWord, Option.some.injEq] at h1 h2
    subst h1; subst h2
    simp [totalDoublings, hLe]
  | cons step rest ih =>
    intro n1 n2 m1 m2 h1 h2 hLe
    simp only [followWord] at h1 h2
    cases hs1 : applyStep step n1 with
    | none => simp [hs1] at h1
    | some u1 =>
      cases hs2 : applyStep step n2 with
      | none => simp [hs2] at h2
      | some u2 =>
        simp only [hs1, hs2, Option.bind_some] at h1 h2
        have hStep := applyStep_diff_equation hs1 hs2 hLe
        have hRest := ih h1 h2 hStep.1
        refine ⟨hRest.1, ?_⟩
        simp only [List.length_cons, totalDoublings, Nat.pow_succ, Nat.pow_add]
        calc 3 ^ rest.length * 3 * (m2 - m1)
          _ = 3 * (3 ^ rest.length * (m2 - m1)) := by ac_rfl
          _ = 3 * (2 ^ totalDoublings rest * (u2 - u1)) := by rw [hRest.2]
          _ = 2 ^ totalDoublings rest * (3 * (u2 - u1)) := by ac_rfl
          _ = 2 ^ totalDoublings rest * (2 ^ doublingCost step * (n2 - n1)) := by rw [hStep.2]
          _ = 2 ^ doublingCost step * 2 ^ totalDoublings rest * (n2 - n1) := by ac_rfl

theorem applyStep_add_even_three {step : SegmentStep} {node target halfShift : Nat}
    (h : applyStep step node = some target) :
    applyStep step (node + 6 * halfShift) = some (target + 2 ^ doublingCost step * (2 * halfShift)) := by
  cases step with
  | shortStep =>
    simp only [applyStep, shortShoot_some_iff] at h ⊢
    rcases h with ⟨hSrc, rfl⟩
    unfold isShortShootSource at hSrc ⊢
    unfold shortShootRaw
    simp only [doublingCost, Nat.pow_one]
    constructor
    · omega
    · omega
  | longStep =>
    simp only [applyStep, longShoot_some_iff] at h ⊢
    rcases h with ⟨hSrc, rfl⟩
    unfold isLongShootSource at hSrc ⊢
    unfold longShootRaw
    simp only [doublingCost]
    constructor
    · omega
    · omega

/-- Exact shift invariance for `inputSpacing` / `outputSpacing`. -/
theorem followWord_add_stride : ∀ (word : LimbWord) {node target : Nat} (copyIndex : Nat),
    followWord word node = some target →
    followWord word (node + copyIndex * inputSpacing word) =
      some (target + copyIndex * outputSpacing word) := by
  intro word
  induction word with
  | nil =>
    intro node target copyIndex h
    simp only [followWord, Option.some.injEq] at h
    subst h
    simp [followWord, inputSpacing, outputSpacing, totalDoublings]
  | cons step rest ih =>
    intro node target copyIndex h
    simp only [followWord] at h ⊢
    cases hs : applyStep step node with
    | none => simp [hs] at h
    | some mid =>
      simp only [hs, Option.bind_some] at h
      have hShiftEq : copyIndex * inputSpacing (step :: rest) =
          6 * (copyIndex * 2 * 3 ^ rest.length) := by
        unfold inputSpacing
        simp only [List.length_cons, Nat.pow_succ]
        have h43 : 4 * 3 = 6 * 2 := rfl
        calc copyIndex * (4 * (3 ^ rest.length * 3))
          _ = copyIndex * (4 * 3) * 3 ^ rest.length := by ac_rfl
          _ = copyIndex * (6 * 2) * 3 ^ rest.length := by rw [h43]
          _ = 6 * (copyIndex * 2 * 3 ^ rest.length) := by ac_rfl
      rw [hShiftEq, applyStep_add_even_three hs]
      simp only [Option.bind_some]
      have hNextShift : 2 ^ doublingCost step * (2 * (copyIndex * 2 * 3 ^ rest.length)) =
          (copyIndex * 2 ^ doublingCost step) * inputSpacing rest := by
        unfold inputSpacing
        have h4 : 2 * 2 = 4 := rfl
        calc 2 ^ doublingCost step * (2 * (copyIndex * 2 * 3 ^ rest.length))
          _ = copyIndex * 2 ^ doublingCost step * ((2 * 2) * 3 ^ rest.length) := by ac_rfl
          _ = copyIndex * 2 ^ doublingCost step * (4 * 3 ^ rest.length) := by rw [h4]
      rw [hNextShift, ih (copyIndex * 2 ^ doublingCost step) h]
      congr 1
      have hOutEq : copyIndex * 2 ^ doublingCost step * outputSpacing rest =
          copyIndex * outputSpacing (step :: rest) := by
        unfold outputSpacing
        simp only [totalDoublings]
        have hExp : doublingCost step + totalDoublings rest + 2 =
            doublingCost step + (totalDoublings rest + 2) := by omega
        rw [hExp, Nat.pow_add, Nat.pow_add, Nat.pow_add]
        ac_rfl
      rw [hOutEq]

/-- Goldie's blue-seed lane invariance: if `firstSeed` produces `word` ending at a vine `V`,
then every row `seedAtRow firstSeed word.length q` produces the exact same limb word `word`
ending at a vine `V`. -/
theorem followLimbToVine_add_lane {word : LimbWord} {firstSeed : Nat} (q : Nat)
    (hLimb : followLimbToVine word firstSeed) :
    followLimbToVine word (seedAtRow firstSeed word.length q) := by
  rcases hLimb with ⟨hSeed, finalVine, hWord, hVine⟩
  have hSeedQ : isSeed (seedAtRow firstSeed word.length q) := by
    unfold isSeed at hSeed ⊢
    unfold seedAtRow seedLanePeriod
    have hMod8 : (q * (8 * 3 ^ (word.length + 1))) % 8 = 0 := by
      have hEq : q * (8 * 3 ^ (word.length + 1)) = 8 * (q * 3 ^ (word.length + 1)) := by ac_rfl
      rw [hEq]; omega
    omega
  have hStride : seedAtRow firstSeed word.length q = firstSeed + (6 * q) * inputSpacing word := by
    unfold seedAtRow seedLanePeriod inputSpacing
    rw [Nat.pow_succ]
    have h24 : 8 * 3 = 6 * 4 := rfl
    calc firstSeed + q * (8 * (3 ^ word.length * 3))
      _ = firstSeed + q * (8 * 3) * 3 ^ word.length := by ac_rfl
      _ = firstSeed + q * (6 * 4) * 3 ^ word.length := by rw [h24]
      _ = firstSeed + 6 * q * (4 * 3 ^ word.length) := by ac_rfl
  refine ⟨hSeedQ, finalVine + (6 * q) * outputSpacing word, ?_, ?_⟩
  · rw [hStride]
    exact followWord_add_stride word (6 * q) hWord
  · unfold isVine at hVine ⊢
    have hEven : (6 * q * outputSpacing word) % 2 = 0 := by
      have hEq : 6 * q * outputSpacing word = 2 * (3 * q * outputSpacing word) := by
        have h6 : 6 = 2 * 3 := rfl
        calc 6 * q * outputSpacing word = (2 * 3) * q * outputSpacing word := by rw [h6]
          _ = 2 * (3 * q * outputSpacing word) := by ac_rfl
      rw [hEq]; omega
    have hDiv3 : (6 * q * outputSpacing word) % 3 = 0 := by
      have hEq : 6 * q * outputSpacing word = 3 * (2 * q * outputSpacing word) := by
        have h6 : 6 = 3 * 2 := rfl
        calc 6 * q * outputSpacing word = (3 * 2) * q * outputSpacing word := by rw [h6]
          _ = 3 * (2 * q * outputSpacing word) := by ac_rfl
      rw [hEq]; omega
    omega

/-- Forced separation: any two distinct entry-class nodes (`n1 % 4 = 1`, `n2 % 4 = 1`, `n1 < n2`)
sharing `word` are separated by exact multiples of `inputSpacing word` and `outputSpacing word`. -/
theorem same_word_forces_spacing {word : LimbWord} {n1 n2 m1 m2 : Nat}
    (h1 : followWord word n1 = some m1)
    (h2 : followWord word n2 = some m2)
    (hEntry1 : n1 % 4 = 1)
    (hEntry2 : n2 % 4 = 1)
    (hLt : n1 < n2) :
    inputSpacing word ∣ (n2 - n1) ∧
    outputSpacing word ∣ (m2 - m1) ∧
    n1 + inputSpacing word ≤ n2 ∧
    m1 + outputSpacing word ≤ m2 := by
  have hDiff := followWord_diff_equation word h1 h2 (Nat.le_of_lt hLt)
  have h3Dvd : 3 ^ word.length ∣ (n2 - n1) :=
    pow_three_dvd_of_mul_eq_pow_two_mul word.length (totalDoublings word) (m2 - m1) (n2 - n1) hDiff.2
  have h4Dvd : 4 ∣ (n2 - n1) := ⟨(n2 - n1) / 4, by omega⟩
  have hInDvd : inputSpacing word ∣ (n2 - n1) :=
    four_mul_pow_three_dvd h4Dvd h3Dvd
  rcases hInDvd with ⟨k, hk⟩
  have hkPos : k ≥ 1 := by
    cases k with
    | zero => simp at hk; omega
    | succ _ => omega
  have hOutEq : m2 - m1 = outputSpacing word * k := by
    have hMul : 3 ^ word.length * (m2 - m1) = 3 ^ word.length * (outputSpacing word * k) := by
      calc 3 ^ word.length * (m2 - m1)
        _ = 2 ^ totalDoublings word * (n2 - n1) := hDiff.2
        _ = 2 ^ totalDoublings word * (4 * 3 ^ word.length * k) := by rw [hk]; rfl
        _ = 3 ^ word.length * ((2 ^ totalDoublings word * 2 ^ 2) * k) := by
          have h4 : 4 = 2 ^ 2 := rfl
          rw [h4]
          ac_rfl
        _ = 3 ^ word.length * (outputSpacing word * k) := by
          unfold outputSpacing
          rw [Nat.pow_add]
    exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 3)) hMul
  have hOutDvd : outputSpacing word ∣ (m2 - m1) := ⟨k, hOutEq⟩
  have hInLe : n1 + inputSpacing word ≤ n2 := by
    have hMulGe : inputSpacing word * 1 ≤ inputSpacing word * k := Nat.mul_le_mul_left _ hkPos
    omega
  have hOutLe : m1 + outputSpacing word ≤ m2 := by
    have hMulGe : outputSpacing word * 1 ≤ outputSpacing word * k := Nat.mul_le_mul_left _ hkPos
    have hMLe : m1 ≤ m2 := hDiff.1
    omega
  exact ⟨⟨k, hk⟩, hOutDvd, hInLe, hOutLe⟩

/-! ## General 3-Adic Draining for Repeated Same-Shape Hit Chains -/

/-- Absolute difference on pure `Nat`. -/
def natDist (a b : Nat) : Nat :=
  if a ≤ b then b - a else a - b

theorem natDist_pos_of_ne {a b : Nat} (hNe : a ≠ b) : natDist a b > 0 := by
  unfold natDist
  split <;> omega

/-- Single-hop 3-adic draining: if `3 ^ k * nextGap = copyStep * gap` with `k ≥ 1`,
`copyStep % 3 ≠ 0`, and `gap > 0`, then `nextGap > 0` and
`threeAdicVal nextGap + k = threeAdicVal gap` (draining `k` factors of 3). -/
theorem threeAdic_draining_step {k copyStep gap nextGap : Nat}
    (_hK : k ≥ 1)
    (hCoprime : copyStep % 3 ≠ 0)
    (hGapPos : gap > 0)
    (hRel : 3 ^ k * nextGap = copyStep * gap) :
    nextGap > 0 ∧ threeAdicVal nextGap + k = threeAdicVal gap := by
  have hCopyPos : copyStep > 0 := by omega
  have hRhsPos : copyStep * gap > 0 := Nat.mul_pos hCopyPos hGapPos
  have hNextPos : nextGap > 0 := by
    cases nextGap with
    | zero => simp at hRel; omega
    | succ _ => omega
  have hVal : threeAdicVal (3 ^ k * nextGap) = threeAdicVal (copyStep * gap) := by rw [hRel]
  rw [threeAdicVal_pow_three_mul k hNextPos, threeAdicVal_coprime_mul hCoprime] at hVal
  exact ⟨hNextPos, by omega⟩

/-- **General 3-Adic Draining Theorem:**
No infinite non-constant chain of repeated same-shape hits can exist when the hit period is
`3 ^ k` (`k ≥ 1`) and the `copy q` step `copyStep` is coprime to 3: every hop drains `k`
factors of 3 from `threeAdicVal (natDist (chain t) (chain (t + 1)))`. -/
theorem threeAdic_draining_no_infinite_hit_chain {k copyStep : Nat}
    (hK : k ≥ 1)
    (hCoprime : copyStep % 3 ≠ 0)
    (chain : Nat → Nat)
    (hNonConst : chain 0 ≠ chain 1)
    (hStep : ∀ t, 3 ^ k * natDist (chain (t + 1)) (chain (t + 2)) =
        copyStep * natDist (chain t) (chain (t + 1))) :
    False := by
  have hBound : ∀ t, natDist (chain t) (chain (t + 1)) > 0 ∧
      threeAdicVal (natDist (chain t) (chain (t + 1))) + t * k =
        threeAdicVal (natDist (chain 0) (chain 1)) := by
    intro t
    induction t with
    | zero =>
      exact ⟨natDist_pos_of_ne hNonConst, by simp⟩
    | succ t ih =>
      have hDr := threeAdic_draining_step hK hCoprime ih.1 (hStep t)
      refine ⟨hDr.1, ?_⟩
      have hIh := ih.2
      have hDrEq := hDr.2
      rw [Nat.succ_mul, ← hIh]
      calc threeAdicVal (natDist (chain (t + 1)) (chain (t + 1 + 1))) + (t * k + k)
        _ = (threeAdicVal (natDist (chain (t + 1)) (chain (t + 2))) + k) + t * k := by ac_rfl
        _ = threeAdicVal (natDist (chain t) (chain (t + 1))) + t * k := by rw [hDrEq]
  have hExceed := (hBound (threeAdicVal (natDist (chain 0) (chain 1)) + 1)).2
  have hMulGe : (threeAdicVal (natDist (chain 0) (chain 1)) + 1) * 1 ≤
      (threeAdicVal (natDist (chain 0) (chain 1)) + 1) * k :=
    Nat.mul_le_mul_left _ hK
  rw [Nat.mul_one] at hMulGe
  omega

/-! ## 2-Adic and 3-Adic Run-Spacing Theorems -/

theorem pow_two_dvd_of_twoAdicVal_ge : ∀ (k n : Nat), n ≥ 1 → twoAdicVal n ≥ k → 2 ^ k ∣ n := by
  intro k
  induction k with
  | zero => intro n _ _; simp
  | succ k ih =>
    intro n hPos hGe
    have hEven : n % 2 = 0 := by
      cases hMod : n % 2 with
      | zero => rfl
      | succ _ =>
        have hOdd : n % 2 = 1 := by omega
        rw [twoAdicVal_odd hOdd] at hGe
        omega
    have hHalfPos : n / 2 ≥ 1 := by omega
    have hEq : n = 2 * (n / 2) := by omega
    have hVal : twoAdicVal n = twoAdicVal (n / 2) + 1 :=
      calc twoAdicVal n
        _ = twoAdicVal (2 * (n / 2)) := by rw [← hEq]
        _ = twoAdicVal (n / 2) + 1 := twoAdicVal_two_mul (by omega)
    rcases ih (n / 2) hHalfPos (by omega) with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    calc n = 2 * (n / 2) := hEq
      _ = 2 * (2 ^ k * q) := by rw [hq]
      _ = 2 ^ (k + 1) * q := by rw [Nat.pow_succ]; ac_rfl

theorem shortShoot_run_spacing {k m1 m2 : Nat}
    (h1 : shortShootDownHops (4 * m1 + 3) ≥ k)
    (h2 : shortShootDownHops (4 * m2 + 3) ≥ k)
    (hLt : m1 < m2) :
    (4 * m1 + 3) + 4 * 2 ^ k ≤ 4 * m2 + 3 := by
  rw [shortShootDownHops_eq_twoAdicVal] at h1 h2
  rcases pow_two_dvd_of_twoAdicVal_ge k (m1 + 1) (by omega) h1 with ⟨q1, hq1⟩
  rcases pow_two_dvd_of_twoAdicVal_ge k (m2 + 1) (by omega) h2 with ⟨q2, hq2⟩
  have hQLt : q1 < q2 := by
    by_cases hGe : q2 ≤ q1
    · have hMul : 2 ^ k * q2 ≤ 2 ^ k * q1 := Nat.mul_le_mul_left _ hGe
      omega
    · omega
  have hDiff : 2 ^ k * q1 + 2 ^ k ≤ 2 ^ k * q2 := by
    have hMul : 2 ^ k * (q1 + 1) ≤ 2 ^ k * q2 := Nat.mul_le_mul_left _ hQLt
    rw [Nat.mul_add, Nat.mul_one] at hMul
    exact hMul
  omega

theorem pow_three_dvd_of_threeAdicVal_ge : ∀ (k n : Nat), n ≥ 1 → threeAdicVal n ≥ k → 3 ^ k ∣ n := by
  intro k
  induction k with
  | zero => intro n _ _; simp
  | succ k ih =>
    intro n hPos hGe
    have hDiv3 : n % 3 = 0 := by
      cases hMod : n % 3 with
      | zero => rfl
      | succ _ =>
        have hNot : n % 3 ≠ 0 := by omega
        rw [threeAdicVal_not_dvd hNot] at hGe
        omega
    have hThirdPos : n / 3 ≥ 1 := by omega
    have hEq : n = 3 * (n / 3) := by omega
    have hVal : threeAdicVal n = threeAdicVal (n / 3) + 1 :=
      calc threeAdicVal n
        _ = threeAdicVal (3 * (n / 3)) := by rw [← hEq]
        _ = threeAdicVal (n / 3) + 1 := threeAdicVal_three_mul (by omega)
    rcases ih (n / 3) hThirdPos (by omega) with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    calc n = 3 * (n / 3) := hEq
      _ = 3 * (3 ^ k * q) := by rw [hq]
      _ = 3 ^ (k + 1) * q := by rw [Nat.pow_succ]; ac_rfl

theorem longShoot_run_spacing {k m1 m2 : Nat}
    (hPos1 : m1 ≥ 1)
    (h1 : longShootDownHops (24 * m1 + 1) ≥ k + 1)
    (h2 : longShootDownHops (24 * m2 + 1) ≥ k + 1)
    (hLt : m1 < m2) :
    (24 * m1 + 1) + 24 * 3 ^ k ≤ 24 * m2 + 1 := by
  have hPos2 : m2 ≥ 1 := by omega
  rw [longShootDownHops_eq_rulerThreeAdic hPos1, rulerThreeAdic_eq_succ (by omega)] at h1
  rw [longShootDownHops_eq_rulerThreeAdic hPos2, rulerThreeAdic_eq_succ (by omega)] at h2
  rcases pow_three_dvd_of_threeAdicVal_ge k m1 hPos1 (by omega) with ⟨q1, hq1⟩
  rcases pow_three_dvd_of_threeAdicVal_ge k m2 hPos2 (by omega) with ⟨q2, hq2⟩
  have hQLt : q1 < q2 := by
    by_cases hGe : q2 ≤ q1
    · have hMul : 3 ^ k * q2 ≤ 3 ^ k * q1 := Nat.mul_le_mul_left _ hGe
      omega
    · omega
  have hDiff : 3 ^ k * q1 + 3 ^ k ≤ 3 ^ k * q2 := by
    have hMul : 3 ^ k * (q1 + 1) ≤ 3 ^ k * q2 := Nat.mul_le_mul_left _ hQLt
    rw [Nat.mul_add, Nat.mul_one] at hMul
    exact hMul
  omega

/-! ## Concrete Verified Hit Tables (Cases A, B, C) and Local Bearer Traces -/

/-- Case A (`G` through `G₅`): exact first-hit rows `q → copy q`, seeds `E₀`, and sprouts `4*bearer+1`. -/
theorem caseA_verified_hits :
    -- G (len 1): E0 = 61 + 72q, vine = 81 + 96q, 1st hit q=1 -> copy=9 (E0=133, sprout=709)
    (seedAtRow 61 1 1 = 133 ∧ sprout (81 + 96 * 1) = 709 ∧ copyRow 61 1 (81 + 96 * 1) = 9) ∧
    -- G2 (len 2): E0 = 181 + 216q, vine = 321 + 384q, 1st hit q=8 -> copy=62 (E0=1909, sprout=13573)
    (seedAtRow 181 2 8 = 1909 ∧ sprout (321 + 384 * 8) = 13573 ∧ copyRow 181 2 (321 + 384 * 8) = 62) ∧
    -- G3 (len 3): E0 = 541 + 648q, vine = 1281 + 1536q, 1st hit q=4 -> copy=45 (E0=3133, sprout=29701)
    (seedAtRow 541 3 4 = 3133 ∧ sprout (1281 + 1536 * 4) = 29701 ∧ copyRow 541 3 (1281 + 1536 * 4) = 45) ∧
    -- G4 (len 4): E0 = 1621 + 1944q, vine = 5121 + 6144q, 1st hit q=69 -> copy=882 (E0=135757, sprout=1716229)
    (seedAtRow 1621 4 69 = 135757 ∧ sprout (5121 + 6144 * 69) = 1716229 ∧ copyRow 1621 4 (5121 + 6144 * 69) = 882) ∧
    -- G5 (len 5): E0 = 4861 + 5832q, vine = 20481 + 24576q, 1st hit q=182 -> copy=3081 (E0=1066285, sprout=17973253)
    (seedAtRow 4861 5 182 = 1066285 ∧ sprout (20481 + 24576 * 182) = 17973253 ∧ copyRow 4861 5 (20481 + 24576 * 182) = 3081) := by
  decide

/-- Case B (`RG` through `RG₅`): exact first-hit rows `q → copy q`, seeds `E₀`, and sprouts of `nodeBeforeVine`. -/
theorem caseB_verified_hits :
    -- RG (len 2): E0 = 173 + 216q, bearer = 115 + 144q, 1st hit q=1 -> copy=4 (E0=389, sprout=1037)
    (seedAtRow 173 2 1 = 389 ∧ sprout (115 + 144 * 1) = 1037 ∧ copyRow 173 2 (115 + 144 * 1) = 4) ∧
    -- RG2 (len 3): E0 = 29 + 648q, bearer = 25 + 576q, 1st hit q=7 -> copy=25 (E0=4565, sprout=16229)
    (seedAtRow 29 3 7 = 4565 ∧ sprout (25 + 576 * 7) = 16229 ∧ copyRow 29 3 (25 + 576 * 7) = 25) ∧
    -- RG3 (len 4): E0 = 1541 + 1944q, bearer = 1825 + 2304q, 1st hit q=23 -> copy=112 (E0=46253, sprout=219269)
    (seedAtRow 1541 4 23 = 46253 ∧ sprout (1825 + 2304 * 23) = 219269 ∧ copyRow 1541 4 (1825 + 2304 * 23) = 112) ∧
    -- RG4 (len 5): E0 = 245 + 5832q, bearer = 385 + 9216q, 1st hit q=18 -> copy=114 (E0=105221, sprout=665093)
    (seedAtRow 245 5 18 = 105221 ∧ sprout (385 + 9216 * 18) = 665093 ∧ copyRow 245 5 (385 + 9216 * 18) = 114) ∧
    -- RG5 (len 6): E0 = 13853 + 17496q, bearer = 29185 + 36864q, 1st hit q=40 -> copy=343 (E0=713693, sprout=6014981)
    (seedAtRow 13853 6 40 = 713693 ∧ sprout (29185 + 36864 * 40) = 6014981 ∧ copyRow 13853 6 (29185 + 36864 * 40) = 343) := by
  decide

/-- Case C (`GR` through `GR₈`): exact first-hit rows `q → copy q`, including the `GR₅` direction flip
from strictly UP (`copy q > q` for `GR–GR₄`) to strictly DOWN (`copy q < q` for `GR₅–GR₈`). -/
theorem caseC_verified_hits :
    -- GR (len 2): q=0 -> copy=1 (UP)
    (seedAtRow 85 2 0 = 85 ∧ sprout (75 + 192 * 0) = 301 ∧ copyRow 85 2 (75 + 192 * 0) = 1) ∧
    -- GR2 (len 3): q=23 -> copy=55 (UP)
    (seedAtRow 229 3 23 = 15133 ∧ sprout (135 + 384 * 23) = 35869 ∧ copyRow 229 3 (135 + 384 * 23) = 55) ∧
    -- GR3 (len 4): q=6 -> copy=10 (UP)
    (seedAtRow 1741 4 6 = 13405 ∧ sprout (687 + 768 * 6) = 21181 ∧ copyRow 1741 4 (687 + 768 * 6) = 10) ∧
    -- GR4 (len 5): q=130 -> copy=137 (UP)
    (seedAtRow 4981 5 130 = 763141 ∧ sprout (1311 + 1536 * 130) = 803965 ∧ copyRow 4981 5 (1311 + 1536 * 130) = 137) ∧
    -- GR5 (len 6): q=265 -> copy=186 (STRICTLY DOWN!)
    (seedAtRow 6925 6 265 = 4643365 ∧ sprout (1215 + 3072 * 265) = 3261181 ∧ copyRow 6925 6 (1215 + 3072 * 265) = 186) ∧
    -- GR6 (len 7): q=2008 -> copy=940 (STRICTLY DOWN)
    (copyRow 18589 7 (2175 + 6144 * 2008) = 940) ∧
    -- GR7 (len 8): q=4990 -> copy=1557 (STRICTLY DOWN)
    (copyRow 141061 8 (11007 + 12288 * 4990) = 1557) ∧
    -- GR8 (len 9): q=2973 -> copy=618 (STRICTLY DOWN)
    (copyRow 403501 9 (20991 + 24576 * 2973) = 618) := by
  decide

/-- Example limb word `RGGR`. -/
def wordRGGR : LimbWord :=
  [SegmentStep.shortStep, SegmentStep.longStep, SegmentStep.longStep, SegmentStep.shortStep]

/-- Example limb word `RRGR`. -/
def wordRRGR : LimbWord :=
  [SegmentStep.shortStep, SegmentStep.shortStep, SegmentStep.longStep, SegmentStep.shortStep]

/-- Example limb word `RRGRGR`. -/
def wordRRGRGR : LimbWord :=
  [SegmentStep.shortStep, SegmentStep.shortStep, SegmentStep.longStep,
   SegmentStep.shortStep, SegmentStep.longStep, SegmentStep.shortStep]

theorem spacing_wordRGGR : inputSpacing wordRGGR = 324 ∧ outputSpacing wordRGGR = 256 := by
  decide

theorem spacing_wordRRGR : inputSpacing wordRRGR = 324 ∧ outputSpacing wordRRGR = 128 := by
  decide

theorem spacing_wordRRGRGR : inputSpacing wordRRGRGR = 2916 ∧ outputSpacing wordRRGRGR = 1024 := by
  decide

/-- Concrete local bearer trace for `RRGR` (`E₀ = 557`, lane period `1,944`):
sole surviving bearer is `n₂ = 247` sprouting `989` (`RRGV`). -/
theorem trace_RRGR_local_bearer :
    nodeAtStep wordRRGR 557 0 = some 557 ∧
    nodeAtStep wordRRGR 557 1 = some 371 ∧
    nodeAtStep wordRRGR 557 2 = some 247 ∧
    nodeAtStep wordRRGR 557 3 = some 329 ∧
    nodeAtStep wordRRGR 557 4 = some 219 ∧
    seedLanePeriod wordRRGR.length = 1944 ∧
    sprout 247 = 989 ∧
    followWord [SegmentStep.shortStep, SegmentStep.shortStep, SegmentStep.longStep] 989 = some 585 ∧
    585 % 3 = 0 := by
  decide

/-- Concrete local bearer trace for `RRGRGR` (`E₀ = 16,757`, lane period `17,496`):
sole surviving bearer is `n₄ = 6,619` sprouting `26,477`, matching the first 5 of 6 steps `RRGRG`
and diverging on step 6. -/
theorem trace_RRGRGR_local_bearer :
    nodeAtStep wordRRGRGR 16757 4 = some 6619 ∧
    nodeAtStep wordRRGRGR 16757 6 = some 5883 ∧
    seedLanePeriod wordRRGRGR.length = 17496 ∧
    sprout 6619 = 26477 ∧
    followWord (wordRRGRGR.take 5) 26477 = some 13945 ∧
    13945 % 3 = 1 := by
  decide

end LeanStructural
