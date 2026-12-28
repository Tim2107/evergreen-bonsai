import Branching
import Vines
import LimbWords

/-!
# BearerRule: Goldie's 5-Case Next-Two-Steps Bearer Rule and Unconditional Shape Elimination

Pure `Nat` formalization (zero size/ratio bounds) of:
1. All **5 universal cases** of the bearer rule for `sprout bearer = 4 * bearer + 1`:
   - Case 1 (followed by `R`): `sprout bearer` is a vine `V` (blind bud / stub).
   - Case 2 (at `V`): `sprout bearer` starts with `G` (long shoot).
   - Case 3 (followed by `GG`): `sprout bearer` spawns `RV` (short shoot stopping at vine).
   - Case 4 (followed by `GV`): `sprout bearer` starts with `RG`.
   - Case 5 (followed by `GR`): `sprout bearer` starts with `RR`.
2. **Exact multi-red run extensions**:
   - Followed by `G R^c G` ⇒ `sprout bearer` spawns `R^(c+1) V`.
   - Followed by `G R^c V` ⇒ `sprout bearer` starts with `R^(c+1) G…`.
3. **Immediate unconditional shape consequences** for single-limb `selfGrafting`:
   - Pure red (`R^length`) never self-grafts.
   - `R_k G_m` (`k ≥ 2`, `m ≥ 1`) never self-grafts.
   - Case B (`RG^g`) isolates a unique candidate bearer: `nodeBeforeVine` (`bearerIdx = g`).
   - Any green-first limb (`G…`, including Case A `G^length` and Case C `GR^r`) isolates a
     unique candidate bearer: `finalVineNode` (`bearerIdx = word.length`).
   - Three-segment `R_a G_b R_c` can only self-graft when `a = c + 1` (with unique bearer at
     `bearerIdx = a + b - 1`).
-/

namespace LeanStructural

private theorem replicate_add (m n : Nat) (x : SegmentStep) :
    List.replicate (m + n) x = List.replicate m x ++ List.replicate n x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih, List.cons_append]

/-! ## Core Doubling-Plus-One Identities -/

/-- Fundamental identity connecting a bearer's `longShoot` to its sprout's `shortShoot`:
`shortShoot (4 * bearer + 1) = some (2 * longShootRaw bearer + 1)`. -/
theorem shortShoot_sprout_of_longShoot {bearer : Nat} (hLong : isLongShootSource bearer) :
    shortShoot (sprout bearer) = some (2 * longShootRaw bearer + 1) := by
  rw [shortShoot_some_iff]
  unfold isLongShootSource at hLong
  unfold isShortShootSource sprout shortShootRaw longShootRaw
  constructor
  · omega
  · omega

/-- Fundamental identity along red runs:
if `u` takes a short shoot, then `2 * u + 1` also takes a short shoot to `2 * shortShootRaw u + 1`. -/
theorem shortShoot_two_mul_add_one {node : Nat} (hShort : isShortShootSource node) :
    shortShoot (2 * node + 1) = some (2 * shortShootRaw node + 1) := by
  rw [shortShoot_some_iff]
  unfold isShortShootSource at hShort ⊢
  unfold shortShootRaw
  constructor
  · omega
  · omega

/-! ## Section 3.1: The 5-Case Next-Two-Steps Bearer Rule -/

/-- **Bearer Rule Case 1:** followed by `R` ⇒ `sprout bearer` is a vine `V` (blind bud / stub). -/
theorem bearerRule_followedBy_R {bearer : Nat} (hR : isShortShootSource bearer) :
    isVine (sprout bearer) := by
  unfold isShortShootSource at hR
  unfold isVine sprout
  omega

/-- **Bearer Rule Case 2:** at vine `V` ⇒ `sprout bearer` starts with `G` (long shoot). -/
theorem bearerRule_at_V {bearer : Nat} (hV : isVine bearer) :
    isLongShootSource (sprout bearer) := by
  unfold isVine at hV
  unfold isLongShootSource sprout
  omega

/-- **Bearer Rule Case 3:** followed by `GG` ⇒ `sprout bearer` spawns `RV`
(1-step short shoot stopping immediately at a vine). -/
theorem bearerRule_followedBy_GG {bearer nextNode : Nat}
    (hG1 : longShoot bearer = some nextNode)
    (hG2 : isLongShootSource nextNode) :
    ∃ redChild, shortShoot (sprout bearer) = some redChild ∧ isVine redChild := by
  rw [longShoot_some_iff] at hG1
  rcases hG1 with ⟨hSrc, rfl⟩
  refine ⟨2 * longShootRaw bearer + 1, shortShoot_sprout_of_longShoot hSrc, ?_⟩
  unfold isLongShootSource at hG2
  unfold isVine
  omega

/-- **Bearer Rule Case 4:** followed by `GV` (node before vine) ⇒ `sprout bearer` starts with `RG`. -/
theorem bearerRule_followedBy_GV {bearer vineChild : Nat}
    (hG : longShoot bearer = some vineChild)
    (hV : isVine vineChild) :
    ∃ redChild, shortShoot (sprout bearer) = some redChild ∧ isLongShootSource redChild := by
  rw [longShoot_some_iff] at hG
  rcases hG with ⟨hSrc, rfl⟩
  have hGreen := longShootRaw_isGreenNode hSrc
  refine ⟨2 * longShootRaw bearer + 1, shortShoot_sprout_of_longShoot hSrc, ?_⟩
  unfold isVine at hV
  unfold isLongShootSource
  omega

/-- **Bearer Rule Case 5:** followed by `GR` ⇒ `sprout bearer` starts with `RR`. -/
theorem bearerRule_followedBy_GR {bearer nextNode : Nat}
    (hG : longShoot bearer = some nextNode)
    (hR : isShortShootSource nextNode) :
    ∃ redChild, shortShoot (sprout bearer) = some redChild ∧ isShortShootSource redChild := by
  rw [longShoot_some_iff] at hG
  rcases hG with ⟨hSrc, rfl⟩
  refine ⟨2 * longShootRaw bearer + 1, shortShoot_sprout_of_longShoot hSrc, ?_⟩
  unfold isShortShootSource at hR ⊢
  omega

/-! ## Section 3.2: Exact Multi-Red Run Extensions (`G R^c G` and `G R^c V`) -/

/-- Tracking `2 * u + 1` through `c` consecutive short shoots. -/
theorem followWord_replicate_short_two_mul_add_one : ∀ (c node target : Nat),
    followWord (List.replicate c SegmentStep.shortStep) node = some target →
    followWord (List.replicate c SegmentStep.shortStep) (2 * node + 1) = some (2 * target + 1) := by
  intro c
  induction c with
  | zero =>
    intro node target h
    simp only [List.replicate_zero, followWord, Option.some.injEq] at h ⊢
    omega
  | succ c ih =>
    intro node target h
    rw [List.replicate_succ] at h ⊢
    simp only [followWord, applyStep] at h ⊢
    cases hs : shortShoot node with
    | none => simp [hs] at h
    | some mid =>
      simp only [hs, Option.bind_some] at h
      rw [shortShoot_some_iff] at hs
      rcases hs with ⟨hSrc, rfl⟩
      rw [shortShoot_two_mul_add_one hSrc]
      simp only [Option.bind_some]
      exact ih (shortShootRaw node) target h

/-- If `bearer` follows `G R^c` to `endNode`, then `sprout bearer` follows `R^(c+1)` to `2 * endNode + 1`. -/
theorem sprout_follows_GRc {c bearer endNode : Nat}
    (h : followWord (SegmentStep.longStep :: List.replicate c SegmentStep.shortStep) bearer = some endNode) :
    followWord (List.replicate (c + 1) SegmentStep.shortStep) (sprout bearer) = some (2 * endNode + 1) := by
  simp only [followWord, applyStep] at h
  cases hg : longShoot bearer with
  | none => simp [hg] at h
  | some firstGreen =>
    simp only [hg, Option.bind_some] at h
    rw [longShoot_some_iff] at hg
    rcases hg with ⟨hSrc, rfl⟩
    rw [List.replicate_succ]
    simp only [followWord, applyStep, shortShoot_sprout_of_longShoot hSrc, Option.bind_some]
    exact followWord_replicate_short_two_mul_add_one c (longShootRaw bearer) endNode h

/-- **Multi-Red Extension 1:** followed by `G R^c G` ⇒ `sprout bearer` spawns `R^(c+1) V`. -/
theorem bearerRule_followedBy_GRcG {c bearer endNode : Nat}
    (h : followWord (SegmentStep.longStep :: List.replicate c SegmentStep.shortStep) bearer = some endNode)
    (hG : isLongShootSource endNode) :
    ∃ redEnd, followWord (List.replicate (c + 1) SegmentStep.shortStep) (sprout bearer) = some redEnd ∧
      isVine redEnd := by
  refine ⟨2 * endNode + 1, sprout_follows_GRc h, ?_⟩
  unfold isLongShootSource at hG
  unfold isVine
  omega

/-- **Multi-Red Extension 2:** followed by `G R^c V` ⇒ `sprout bearer` starts with `R^(c+1) G…`. -/
theorem bearerRule_followedBy_GRcV {c bearer vineEnd : Nat}
    (h : followWord (SegmentStep.longStep :: List.replicate c SegmentStep.shortStep) bearer = some vineEnd)
    (hV : isVine vineEnd) :
    ∃ redEnd, followWord (List.replicate (c + 1) SegmentStep.shortStep) (sprout bearer) = some redEnd ∧
      isLongShootSource redEnd := by
  have hOddPos : isOdd vineEnd ∧ vineEnd ≥ 3 := by
    unfold isVine at hV
    have hGe1 : vineEnd ≥ 1 := by
      simp only [followWord, applyStep] at h
      cases hg : longShoot bearer with
      | none => simp [hg] at h
      | some firstGreen =>
        simp only [hg, Option.bind_some] at h
        have hMid := applyStep_output_odd_pos (step := SegmentStep.longStep) hg
        exact (followWord_output_odd_pos hMid.1 hMid.2 h).2
    exact ⟨hV.1, by omega⟩
  refine ⟨2 * vineEnd + 1, sprout_follows_GRc h, ?_⟩
  unfold isVine at hV
  unfold isLongShootSource
  omega

/-! ## Section 3.3: Helper Splitting Lemma for `followLimbToVine` and `nodeAtStep` -/

theorem split_word_at_bearer {word : LimbWord} {seed bearerIdx bearer finalVine : Nat}
    (hFull : followWord word seed = some finalVine)
    (hNode : nodeAtStep word seed bearerIdx = some bearer) :
    followWord (word.drop bearerIdx) bearer = some finalVine := by
  unfold nodeAtStep at hNode
  have hSplit : word.take bearerIdx ++ word.drop bearerIdx = word := List.take_append_drop bearerIdx word
  rw [← hSplit, followWord_append, hNode] at hFull
  simpa using hFull

/-! ## Unconditional Shape Eliminations and Unique-Bearer Isolations -/

/-- **Shape Elimination 1:** Pure red limbs (`R^length`, `length ≥ 1`) NEVER self-graft. -/
theorem pureRed_never_selfGrafts (len seed bearerIdx : Nat) (hLen : len ≥ 1) :
    ¬ selfGrafting (List.replicate len SegmentStep.shortStep) seed bearerIdx := by
  intro ⟨⟨_, finalVine, hFull, hVine⟩, hLe, bearer, hNode, hSprout⟩
  have hRem := split_word_at_bearer hFull hNode
  rw [List.length_replicate] at hLe
  rw [List.drop_replicate] at hRem
  -- Look at the first step of seed (which must be shortStep since len ≥ 1)
  have hSeedShort : isShortShootSource seed := by
    cases len with
    | zero => omega
    | succ l =>
      rw [List.replicate_succ] at hFull
      simp only [followWord, applyStep] at hFull
      cases hs : shortShoot seed with
      | none => simp [hs] at hFull
      | some _ => exact (shortShoot_some_iff.mp hs).1
  by_cases hEnd : bearerIdx = len
  · -- bearer = finalVine, so sprout bearer starts with G, contradicting seed starting with R
    subst hEnd
    simp only [Nat.sub_self, List.replicate_zero, followWord, Option.some.injEq] at hRem
    subst hRem
    have hLong : isLongShootSource (sprout bearer) := bearerRule_at_V hVine
    rw [hSprout] at hLong
    unfold isLongShootSource at hLong
    unfold isShortShootSource at hSeedShort
    omega
  · -- bearer is followed by R, so sprout bearer is V, contradicting seed starting with R
    have hRemPos : len - bearerIdx ≥ 1 := by omega
    cases hDiff : len - bearerIdx with
    | zero => omega
    | succ r =>
      rw [hDiff, List.replicate_succ] at hRem
      simp only [followWord, applyStep] at hRem
      cases hs : shortShoot bearer with
      | none => simp [hs] at hRem
      | some _ =>
        have hBearerR : isShortShootSource bearer := (shortShoot_some_iff.mp hs).1
        have hSpV : isVine (sprout bearer) := bearerRule_followedBy_R hBearerR
        rw [hSprout] at hSpV
        unfold isVine at hSpV
        unfold isShortShootSource at hSeedShort
        omega

/-- **Shape Elimination 2:** `R_k G_m` (`k ≥ 2`, `m ≥ 1`) NEVER self-grafts. -/
theorem twoOrMoreRedThenGreen_never_selfGrafts (k m seed bearerIdx : Nat)
    (hK : k ≥ 2) (_hM : m ≥ 1) :
    ¬ selfGrafting (List.replicate k SegmentStep.shortStep ++ List.replicate m SegmentStep.longStep)
        seed bearerIdx := by
  intro ⟨⟨_, finalVine, hFull, hVine⟩, hLe, bearer, hNode, hSprout⟩
  have hRem := split_word_at_bearer hFull hNode
  -- Seed must start with RR (since k ≥ 2)
  have hSeedRR : ∃ n1, shortShoot seed = some n1 ∧ isShortShootSource n1 := by
    cases k with
    | zero => omega
    | succ k1 =>
      cases k1 with
      | zero => omega
      | succ k2 =>
        rw [List.replicate_succ, List.replicate_succ] at hFull
        simp only [List.cons_append, followWord, applyStep] at hFull
        cases hs1 : shortShoot seed with
        | none => simp [hs1] at hFull
        | some n1 =>
          simp only [hs1, Option.bind_some] at hFull
          cases hs2 : shortShoot n1 with
          | none => simp [hs2] at hFull
          | some _ => exact ⟨n1, rfl, (shortShoot_some_iff.mp hs2).1⟩
  rcases hSeedRR with ⟨n1, hSeedR1, hN1R⟩
  have hSeedR : isShortShootSource seed := (shortShoot_some_iff.mp hSeedR1).1
  -- Split bearerIdx into: < k (followed by R), < k + m - 1 (followed by GG), = k + m - 1 (followed by GV), = k + m (at V)
  simp only [List.length_append, List.length_replicate] at hLe
  by_cases hInR : bearerIdx < k
  · -- bearer is followed by R → sprout is V
    have hDrop : (List.replicate k SegmentStep.shortStep ++ List.replicate m SegmentStep.longStep).drop bearerIdx =
        List.replicate (k - bearerIdx) SegmentStep.shortStep ++ List.replicate m SegmentStep.longStep := by
      rw [List.drop_append, List.drop_replicate]
      have hZero : bearerIdx - k = 0 := by omega
      simp [hZero]
    rw [hDrop] at hRem
    cases hDiff : k - bearerIdx with
    | zero => omega
    | succ r =>
      rw [hDiff, List.replicate_succ] at hRem
      simp only [List.cons_append, followWord, applyStep] at hRem
      cases hs : shortShoot bearer with
      | none => simp [hs] at hRem
      | some _ =>
        have hV := bearerRule_followedBy_R (shortShoot_some_iff.mp hs).1
        rw [hSprout] at hV
        unfold isVine at hV
        unfold isShortShootSource at hSeedR
        omega
  · -- bearerIdx ≥ k: remainder is List.replicate (m - (bearerIdx - k)) longStep
    have hDrop : (List.replicate k SegmentStep.shortStep ++ List.replicate m SegmentStep.longStep).drop bearerIdx =
        List.replicate (m - (bearerIdx - k)) SegmentStep.longStep := by
      rw [List.drop_append, List.drop_replicate, List.drop_replicate]
      have hZero : k - bearerIdx = 0 := by omega
      simp [hZero]
    rw [hDrop] at hRem
    cases hRemG : m - (bearerIdx - k) with
    | zero =>
      -- At final vine V → sprout starts with G, contradicting seed starting with R
      rw [hRemG] at hRem
      simp only [List.replicate_zero, followWord, Option.some.injEq] at hRem
      subst hRem
      have hG := bearerRule_at_V hVine
      rw [hSprout] at hG
      unfold isLongShootSource at hG
      unfold isShortShootSource at hSeedR
      omega
    | succ rem1 =>
      cases rem1 with
      | zero =>
        -- Followed by GV → sprout starts with RG, contradicting seed starting with RR
        rw [hRemG, List.replicate_one] at hRem
        simp only [followWord, applyStep] at hRem
        cases hg : longShoot bearer with
        | none => simp [hg] at hRem
        | some vChild =>
          simp only [hg, Option.bind_some, Option.some.injEq] at hRem
          subst hRem
          rcases bearerRule_followedBy_GV hg hVine with ⟨redChild, hSpR, hRedG⟩
          rw [hSprout, hSeedR1] at hSpR
          simp only [Option.some.injEq] at hSpR
          subst hSpR
          unfold isLongShootSource at hRedG
          unfold isShortShootSource at hN1R
          omega
      | succ rem2 =>
        -- Followed by GG → sprout spawns RV, contradicting seed starting with RR
        rw [hRemG, List.replicate_succ, List.replicate_succ] at hRem
        simp only [followWord, applyStep] at hRem
        cases hg1 : longShoot bearer with
        | none => simp [hg1] at hRem
        | some g1 =>
          simp only [hg1, Option.bind_some] at hRem
          cases hg2 : longShoot g1 with
          | none => simp [hg2] at hRem
          | some _ =>
            rcases bearerRule_followedBy_GG hg1 (longShoot_some_iff.mp hg2).1 with ⟨redChild, hSpR, hRedV⟩
            rw [hSprout, hSeedR1] at hSpR
            simp only [Option.some.injEq] at hSpR
            subst hSpR
            unfold isVine at hRedV
            unfold isShortShootSource at hN1R
            omega

/-- **Unique Bearer Isolation (Case B, `RG^g`):**
For any `g ≥ 1`, the ONLY possible self-grafting bearer on `RG^g` is `nodeBeforeVine` (`bearerIdx = g`). -/
theorem caseB_unique_bearer_is_nodeBeforeVine {g seed bearerIdx : Nat} (hG : g ≥ 1)
    (hSG : selfGrafting (SegmentStep.shortStep :: List.replicate g SegmentStep.longStep) seed bearerIdx) :
    bearerIdx = g := by
  rcases hSG with ⟨⟨_, finalVine, hFull, hVine⟩, hLe, bearer, hNode, hSprout⟩
  have hRem := split_word_at_bearer hFull hNode
  simp only [List.length_cons, List.length_replicate] at hLe
  -- Seed starts with RG
  have hSeedRG : ∃ n1, shortShoot seed = some n1 ∧ isLongShootSource n1 := by
    cases g with
    | zero => omega
    | succ g' =>
      rw [List.replicate_succ] at hFull
      simp only [followWord, applyStep] at hFull
      cases hs : shortShoot seed with
      | none => simp [hs] at hFull
      | some n1 =>
        simp only [hs, Option.bind_some] at hFull
        cases hg1 : longShoot n1 with
        | none => simp [hg1] at hFull
        | some _ => exact ⟨n1, rfl, (longShoot_some_iff.mp hg1).1⟩
  rcases hSeedRG with ⟨n1, hSeedR1, hN1G⟩
  have hSeedR : isShortShootSource seed := (shortShoot_some_iff.mp hSeedR1).1
  cases bearerIdx with
  | zero =>
    -- bearerIdx = 0 → bearer = seed, followed by R → sprout is V
    simp only [List.drop_zero, followWord, applyStep] at hRem
    cases hs : shortShoot bearer with
    | none => simp [hs] at hRem
    | some _ =>
      have hV := bearerRule_followedBy_R (shortShoot_some_iff.mp hs).1
      rw [hSprout] at hV
      unfold isVine at hV
      unfold isShortShootSource at hSeedR
      omega
  | succ idx =>
    simp only [List.drop_succ_cons, List.drop_replicate] at hRem
    cases hRemG : g - idx with
    | zero =>
      -- bearerIdx = g + 1 (at final vine V) → sprout starts with G, contradicting seed starting with R
      rw [hRemG] at hRem
      simp only [List.replicate_zero, followWord, Option.some.injEq] at hRem
      subst hRem
      have hSpG := bearerRule_at_V hVine
      rw [hSprout] at hSpG
      unfold isLongShootSource at hSpG
      unfold isShortShootSource at hSeedR
      omega
    | succ rem1 =>
      cases rem1 with
      | zero =>
        -- g - idx = 1 ⇒ idx + 1 = g (nodeBeforeVine)!
        omega
      | succ rem2 =>
        -- Followed by GG → sprout spawns RV, contradicting seed starting with RG
        rw [hRemG, List.replicate_succ, List.replicate_succ] at hRem
        simp only [followWord, applyStep] at hRem
        cases hg1 : longShoot bearer with
        | none => simp [hg1] at hRem
        | some g1 =>
          simp only [hg1, Option.bind_some] at hRem
          cases hg2 : longShoot g1 with
          | none => simp [hg2] at hRem
          | some _ =>
            rcases bearerRule_followedBy_GG hg1 (longShoot_some_iff.mp hg2).1 with ⟨redChild, hSpR, hRedV⟩
            rw [hSprout, hSeedR1] at hSpR
            simp only [Option.some.injEq] at hSpR
            subst hSpR
            unfold isVine at hRedV
            unfold isLongShootSource at hN1G
            omega

/-- **Unique Bearer Isolation (Case A `G^length`, Case C `GR^r`, and ALL green-first limbs `G…`):**
For any limb starting with a long shoot, the ONLY possible self-grafting bearer is
`finalVineNode` (`bearerIdx = word.length`). -/
theorem greenFirst_unique_bearer_is_finalVineNode {rest : LimbWord} {seed bearerIdx : Nat}
    (hSG : selfGrafting (SegmentStep.longStep :: rest) seed bearerIdx) :
    bearerIdx = (SegmentStep.longStep :: rest).length := by
  rcases hSG with ⟨⟨_, finalVine, hFull, _⟩, hLe, bearer, hNode, hSprout⟩
  have hRem := split_word_at_bearer hFull hNode
  -- Seed starts with G
  have hSeedG : isLongShootSource seed := by
    simp only [followWord, applyStep] at hFull
    cases hg : longShoot seed with
    | none => simp [hg] at hFull
    | some _ => exact (longShoot_some_iff.mp hg).1
  by_cases hEnd : bearerIdx = (SegmentStep.longStep :: rest).length
  · exact hEnd
  · -- bearerIdx < word.length, so word.drop bearerIdx is non-empty!
    have hLt : bearerIdx < (SegmentStep.longStep :: rest).length := by omega
    cases hDrop : (SegmentStep.longStep :: rest).drop bearerIdx with
    | nil =>
      have hLenDrop : ((SegmentStep.longStep :: rest).drop bearerIdx).length =
          (SegmentStep.longStep :: rest).length - bearerIdx := List.length_drop
      rw [hDrop] at hLenDrop
      simp only [List.length_nil] at hLenDrop
      omega
    | cons nextStep tail =>
      rw [hDrop] at hRem
      simp only [followWord] at hRem
      cases nextStep with
      | shortStep =>
        -- Followed by R → sprout is V, contradicting seed starting with G
        simp only [applyStep] at hRem
        cases hs : shortShoot bearer with
        | none => simp [hs] at hRem
        | some _ =>
          have hV := bearerRule_followedBy_R (shortShoot_some_iff.mp hs).1
          rw [hSprout] at hV
          unfold isVine at hV
          unfold isLongShootSource at hSeedG
          omega
      | longStep =>
        -- Followed by G → sprout starts with R, contradicting seed starting with G
        simp only [applyStep] at hRem
        cases hg : longShoot bearer with
        | none => simp [hg] at hRem
        | some _ =>
          have hSpR := shortShoot_sprout_of_longShoot (longShoot_some_iff.mp hg).1
          rw [hSprout] at hSpR
          have hSeedR : isShortShootSource seed := (shortShoot_some_iff.mp hSpR).1
          unfold isShortShootSource at hSeedR
          unfold isLongShootSource at hSeedG
          omega

/-- **Three-Segment `R_a G_b R_c` Shape Law:**
For `a ≥ 1, b ≥ 1, c ≥ 1`, a 3-segment limb `R_a G_b R_c` can ONLY self-graft when `a = c + 1`
(and its unique bearer is the joint `bearerIdx = a + b - 1` followed by `G R^c V`). -/
theorem threeSegment_RGR_requires_a_eq_c_succ {a b c seed bearerIdx : Nat}
    (hA : a ≥ 1) (hB : b ≥ 1) (hC : c ≥ 1)
    (hSG : selfGrafting
      (List.replicate a SegmentStep.shortStep ++
       List.replicate b SegmentStep.longStep ++
       List.replicate c SegmentStep.shortStep) seed bearerIdx) :
    a = c + 1 ∧ bearerIdx = a + b - 1 := by
  rcases hSG with ⟨⟨_, finalVine, hFull, hVine⟩, hLe, bearer, hNode, hSprout⟩
  have hRem := split_word_at_bearer hFull hNode
  -- Seed starts with R^a G (followed by a short shoots then a long shoot)
  have hSeedRaG : ∃ afterR, followWord (List.replicate a SegmentStep.shortStep) seed = some afterR ∧
      isLongShootSource afterR := by
    rw [List.append_assoc, followWord_append] at hFull
    cases h1 : followWord (List.replicate a SegmentStep.shortStep) seed with
    | none => simp [h1] at hFull
    | some afterR =>
      simp only [h1, Option.bind_some] at hFull
      cases b with
      | zero => omega
      | succ b' =>
        rw [List.replicate_succ] at hFull
        simp only [List.cons_append, followWord, applyStep] at hFull
        cases hg : longShoot afterR with
        | none => simp [hg] at hFull
        | some _ => exact ⟨afterR, rfl, (longShoot_some_iff.mp hg).1⟩
  rcases hSeedRaG with ⟨afterR, hSeedRa, hAfterRG⟩
  have hSeedR : isShortShootSource seed := by
    cases a with
    | zero => omega
    | succ a' =>
      rw [List.replicate_succ] at hSeedRa
      simp only [followWord, applyStep] at hSeedRa
      cases hs : shortShoot seed with
      | none => simp [hs] at hSeedRa
      | some _ => exact (shortShoot_some_iff.mp hs).1
  simp only [List.length_append, List.length_replicate] at hLe
  -- Split bearerIdx into 5 regions:
  -- 1. bearerIdx < a (followed by R → sprout is V)
  -- 2. a ≤ bearerIdx < a + b - 1 (followed by GG → sprout is RV, cannot match R^a G since a ≥ 1 and after R^1 is V ≠ G/R)
  -- 3. bearerIdx = a + b - 1 (followed by G R^c V → sprout starts with R^(c+1) G! Forces a = c + 1!)
  -- 4. a + b ≤ bearerIdx < a + b + c (followed by R → sprout is V)
  -- 5. bearerIdx = a + b + c (at V → sprout starts with G)
  by_cases h1 : bearerIdx < a
  · have hDrop : (List.replicate a SegmentStep.shortStep ++ List.replicate b SegmentStep.longStep ++
        List.replicate c SegmentStep.shortStep).drop bearerIdx =
        List.replicate (a - bearerIdx) SegmentStep.shortStep ++
        (List.replicate b SegmentStep.longStep ++ List.replicate c SegmentStep.shortStep) := by
      rw [List.append_assoc, List.drop_append, List.drop_replicate]
      have hZ : bearerIdx - a = 0 := by omega
      simp [hZ]
    rw [hDrop] at hRem
    cases hD : a - bearerIdx with
    | zero => omega
    | succ d =>
      rw [hD, List.replicate_succ] at hRem
      simp only [List.cons_append, followWord, applyStep] at hRem
      cases hs : shortShoot bearer with
      | none => simp [hs] at hRem
      | some _ =>
        have hV := bearerRule_followedBy_R (shortShoot_some_iff.mp hs).1
        rw [hSprout] at hV
        unfold isVine at hV
        unfold isShortShootSource at hSeedR
        omega
  · by_cases h2 : bearerIdx < a + b - 1
    · -- Followed by GG → sprout spawns RV
      have hDrop : (List.replicate a SegmentStep.shortStep ++ List.replicate b SegmentStep.longStep ++
          List.replicate c SegmentStep.shortStep).drop bearerIdx =
          List.replicate (b - (bearerIdx - a)) SegmentStep.longStep ++
          List.replicate c SegmentStep.shortStep := by
        rw [List.append_assoc, List.drop_append, List.drop_replicate]
        have hZ : a - bearerIdx = 0 := by omega
        simp only [hZ, List.replicate_zero, List.nil_append]
        rw [List.drop_append, List.drop_replicate]
        have hZ2 : bearerIdx - a - b = 0 := by omega
        simp [hZ2]
      rw [hDrop] at hRem
      have hGe2 : b - (bearerIdx - a) ≥ 2 := by omega
      cases hD1 : b - (bearerIdx - a) with
      | zero => omega
      | succ d1 =>
        cases d1 with
        | zero => omega
        | succ d2 =>
          rw [hD1, List.replicate_succ, List.replicate_succ] at hRem
          simp only [List.cons_append, followWord, applyStep] at hRem
          cases hg1 : longShoot bearer with
          | none => simp [hg1] at hRem
          | some g1 =>
            simp only [hg1, Option.bind_some] at hRem
            cases hg2 : longShoot g1 with
            | none => simp [hg2] at hRem
            | some _ =>
              rcases bearerRule_followedBy_GG hg1 (longShoot_some_iff.mp hg2).1 with ⟨redChild, hSpR, hRedV⟩
              rw [hSprout] at hSpR
              cases a with
              | zero => omega
              | succ a' =>
                rw [List.replicate_succ] at hSeedRa
                simp only [followWord, applyStep, hSpR, Option.bind_some] at hSeedRa
                cases a' with
                | zero =>
                  simp only [List.replicate_zero, followWord, Option.some.injEq] at hSeedRa
                  subst hSeedRa
                  unfold isVine at hRedV
                  unfold isLongShootSource at hAfterRG
                  omega
                | succ a'' =>
                  rw [List.replicate_succ] at hSeedRa
                  simp only [followWord, applyStep, vine_no_shortShoot hRedV] at hSeedRa
                  simp at hSeedRa
    · by_cases h3 : bearerIdx = a + b - 1
      · -- The unique surviving bearer: followed by G R^c V → sprout starts with R^(c+1) G!
        have hDrop : (List.replicate a SegmentStep.shortStep ++ List.replicate b SegmentStep.longStep ++
            List.replicate c SegmentStep.shortStep).drop bearerIdx =
            SegmentStep.longStep :: List.replicate c SegmentStep.shortStep := by
          rw [List.append_assoc, List.drop_append, List.drop_replicate]
          have hZ : a - bearerIdx = 0 := by omega
          simp only [hZ, List.replicate_zero, List.nil_append]
          rw [List.drop_append, List.drop_replicate]
          have hOne : b - (bearerIdx - a) = 1 := by omega
          have hZ2 : bearerIdx - a - b = 0 := by omega
          simp [hOne, hZ2]
        rw [hDrop] at hRem
        rcases bearerRule_followedBy_GRcV hRem hVine with ⟨redEnd, hSpRc, hRedEndG⟩
        rw [hSprout] at hSpRc
        -- Now seed follows R^a to afterR (which is G) AND seed follows R^(c+1) to redEnd (which is G).
        -- Because R and G are disjoint at every node, we MUST have a = c + 1!
        have hEqAC : a = c + 1 := by
          by_cases hLt : a < c + 1
          · have hSplit : List.replicate (c + 1) SegmentStep.shortStep =
                List.replicate a SegmentStep.shortStep ++ List.replicate (c + 1 - a) SegmentStep.shortStep := by
              rw [← replicate_add]
              congr 1; omega
            rw [hSplit, followWord_append, hSeedRa] at hSpRc
            simp only [Option.bind_some] at hSpRc
            cases hD : c + 1 - a with
            | zero => omega
            | succ d =>
              rw [hD, List.replicate_succ] at hSpRc
              simp only [followWord, applyStep] at hSpRc
              cases hs : shortShoot afterR with
              | none => simp [hs] at hSpRc
              | some _ =>
                have hR := (shortShoot_some_iff.mp hs).1
                unfold isShortShootSource at hR
                unfold isLongShootSource at hAfterRG
                omega
          · by_cases hGt : c + 1 < a
            · have hSplit : List.replicate a SegmentStep.shortStep =
                  List.replicate (c + 1) SegmentStep.shortStep ++ List.replicate (a - (c + 1)) SegmentStep.shortStep := by
                rw [← replicate_add]
                congr 1; omega
              rw [hSplit, followWord_append, hSpRc] at hSeedRa
              simp only [Option.bind_some] at hSeedRa
              cases hD : a - (c + 1) with
              | zero => omega
              | succ d =>
                rw [hD, List.replicate_succ] at hSeedRa
                simp only [followWord, applyStep] at hSeedRa
                cases hs : shortShoot redEnd with
                | none => simp [hs] at hSeedRa
                | some _ =>
                  have hR := (shortShoot_some_iff.mp hs).1
                  unfold isShortShootSource at hR
                  unfold isLongShootSource at hRedEndG
                  omega
            · omega
        exact ⟨hEqAC, h3⟩
      · by_cases h4 : bearerIdx < a + b + c
        · -- Followed by R in final red segment → sprout is V
          have hDrop : (List.replicate a SegmentStep.shortStep ++ List.replicate b SegmentStep.longStep ++
              List.replicate c SegmentStep.shortStep).drop bearerIdx =
              List.replicate (c - (bearerIdx - (a + b))) SegmentStep.shortStep := by
            rw [List.drop_append, List.drop_replicate]
            have hLenAB : (List.replicate a SegmentStep.shortStep ++ List.replicate b SegmentStep.longStep).length = a + b := by
              simp
            rw [hLenAB]
            have hZ : a + b ≤ bearerIdx := by omega
            have hDropNil : (List.replicate a SegmentStep.shortStep ++ List.replicate b SegmentStep.longStep).drop bearerIdx = [] :=
              List.drop_eq_nil_of_le (by rw [hLenAB]; exact hZ)
            rw [hDropNil, List.nil_append]
          rw [hDrop] at hRem
          cases hD : c - (bearerIdx - (a + b)) with
          | zero => omega
          | succ d =>
            rw [hD, List.replicate_succ] at hRem
            simp only [followWord, applyStep] at hRem
            cases hs : shortShoot bearer with
            | none => simp [hs] at hRem
            | some _ =>
              have hV := bearerRule_followedBy_R (shortShoot_some_iff.mp hs).1
              rw [hSprout] at hV
              unfold isVine at hV
              unfold isShortShootSource at hSeedR
              omega
        · -- At final vine V → sprout starts with G, contradicting seed starting with R
          have hAtEnd : bearerIdx = a + b + c := by omega
          have hDropNil : (List.replicate a SegmentStep.shortStep ++ List.replicate b SegmentStep.longStep ++
              List.replicate c SegmentStep.shortStep).drop bearerIdx = [] :=
            List.drop_eq_nil_of_le (by simp; omega)
          rw [hDropNil] at hRem
          simp only [followWord, Option.some.injEq] at hRem
          subst hRem
          have hG := bearerRule_at_V hVine
          rw [hSprout] at hG
          unfold isLongShootSource at hG
          unfold isShortShootSource at hSeedR
          omega

end LeanStructural
