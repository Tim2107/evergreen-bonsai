import ShrinkingSealed

/-!
# ThreeSegmentSealed: Three-Segment Green-Start Stand `G_a R_b G_c`

Pure `Nat` formalization in Goldie's botanical naming (`0 sorry`, standard axioms only).

The three-segment green-start word is `a` long shoots (green), then `b` short shoots (red),
then `c` long shoots (green): `threeSegWord a b c`.

1. **Universal exact walk identities (all `a, b, c`):** green-run and red-run identities,
   the three-segment Bearer identity, and the Created Seed identity
   `3 ^ (a+b+c) * sprout bearer + threeSegConstPos a b c
      = 2 ^ (2*a+b+2*c+2) * seed + threeSegConstNeg a b c`,
   written without any subtraction.
2. **Universal shrinking sealing (all `a, b, c ≥ 1`):** when
   `2 ^ (2*a+b+2*c+2) ≤ 3 ^ (a+b+c)`, the Created Seed is strictly below the Starting Seed,
   so the vine-tip scion candidate is sealed for every Starting Seed.
3. **Universal outgrowing Balance Point characterization (all `a, b, c`):** when
   `2 ^ (2*a+b+2*c+2) > 3 ^ (a+b+c)`, the Created Seed lies above the Starting Seed exactly when
   the Starting Seed lies above the Balance Point, and equals it exactly when the Starting Seed
   sits on the Balance Point. If the Balance Point numerator is not divisible by the slope,
   the Balance Point is not an integer and the vine-tip scion candidate is sealed for every
   Starting Seed.
4. **All ten Tier 1 and Tier 2 boundary columns:** the Balance Point is not an integer, the
   vine-tip scion candidate is sealed for every Starting Seed, and the Distance is strictly
   positive for every Starting Seed above the Balance Point floor, including the exact
   `m = 0` shape-matched Starting Seed `E0`.
-/

namespace LeanStructural

/-! ## Part 1: Three-segment green-start word and universal exact walk identities -/

/-- Three-segment green-start limb word `G_a R_b G_c`. -/
def threeSegWord (a b c : Nat) : LimbWord :=
  List.replicate a SegmentStep.longStep ++ List.replicate b SegmentStep.shortStep ++
    List.replicate c SegmentStep.longStep

/-- Positive constant on the Created Seed side of the Created Seed identity. -/
def threeSegConstPos (a b c : Nat) : Nat :=
  2 ^ (2 * a + b + 2 * c + 2) + 2 ^ (2 * c + 3) * 3 ^ (a + b)

/-- Constant on the Starting Seed side of the Created Seed identity. -/
def threeSegConstNeg (a b c : Nat) : Nat :=
  2 ^ (b + 2 * c + 3) * 3 ^ a + 5 * 3 ^ (a + b + c)

/-- Slope of the Distance line of the three-segment green-start stand (outgrowing columns). -/
def threeSegSlope (a b c : Nat) : Nat :=
  2 ^ (2 * a + b + 2 * c + 2) - 3 ^ (a + b + c)

/-- Balance Point numerator `threeSegConstPos - threeSegConstNeg` (the Balance Point is this
numerator divided by `threeSegSlope`). -/
def threeSegBalanceNum (a b c : Nat) : Nat :=
  threeSegConstPos a b c - threeSegConstNeg a b c

theorem threeSegWord_length (a b c : Nat) : (threeSegWord a b c).length = a + b + c := by
  simp [threeSegWord, List.length_append, List.length_replicate]
  omega

theorem totalDoublings_replicate_long (n : Nat) :
    totalDoublings (List.replicate n SegmentStep.longStep) = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, totalDoublings, ih]
    simp [doublingCost]
    omega

theorem totalDoublings_replicate_short (n : Nat) :
    totalDoublings (List.replicate n SegmentStep.shortStep) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, totalDoublings, ih]
    simp [doublingCost]
    omega

theorem threeSegWord_totalDoublings (a b c : Nat) :
    totalDoublings (threeSegWord a b c) = 2 * a + b + 2 * c := by
  simp only [threeSegWord, totalDoublings_append, totalDoublings_replicate_long,
    totalDoublings_replicate_short]

/-- Splitting a successful walk at a concatenation point. -/
theorem followWord_append_split {word1 word2 : LimbWord} {start target : Nat}
    (h : followWord (word1 ++ word2) start = some target) :
    ∃ mid, followWord word1 start = some mid ∧ followWord word2 mid = some target := by
  rw [followWord_append] at h
  cases hMid : followWord word1 start with
  | none =>
    rw [hMid] at h
    simp at h
  | some mid =>
    rw [hMid] at h
    exact ⟨mid, rfl, h⟩

/-- **Green run identity** (`n` long shoots): `3^n * target + 4^n = 4^n * start + 3^n`. -/
theorem greenRun_identity (n : Nat) :
    ∀ start target : Nat,
      followWord (List.replicate n SegmentStep.longStep) start = some target →
      3 ^ n * target + 2 ^ (2 * n) = 2 ^ (2 * n) * start + 3 ^ n := by
  induction n with
  | zero =>
    intro start target h
    simp [followWord] at h
    subst h
    simp
  | succ n ih =>
    intro start target h
    rw [List.replicate_succ] at h
    simp only [followWord] at h
    cases hStep : applyStep SegmentStep.longStep start with
    | none =>
      rw [hStep] at h
      simp at h
    | some mid =>
      rw [hStep] at h
      simp only [Option.bind_some] at h
      have hStepEq := applyStep_exact_eq SegmentStep.longStep start mid hStep
      simp [stepMultiplier] at hStepEq
      have hRest := ih mid target h
      have e1 : 2 * (n + 1) = 2 * n + 2 := by omega
      have hPow2 : 2 ^ (2 * (n + 1)) = 4 * 2 ^ (2 * n) := by
        rw [e1, Nat.pow_add, Nat.mul_comm]
      have hPow3 : 3 ^ (n + 1) = 3 * 3 ^ n := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hPow2, hPow3]
      have hMul : 3 * (3 ^ n * target + 2 ^ (2 * n)) = 3 * (2 ^ (2 * n) * mid + 3 ^ n) :=
        congrArg (fun x => 3 * x) hRest
      -- 3 * (2^(2n) * mid) + 2^(2n) = 2^(2n) * (3 * mid + 1) = 2^(2n) * 4 * start
      have key : 3 * (2 ^ (2 * n) * mid) + 2 ^ (2 * n) = 4 * 2 ^ (2 * n) * start := by
        calc
          3 * (2 ^ (2 * n) * mid) + 2 ^ (2 * n) = 2 ^ (2 * n) * (3 * mid + 1) := by
            rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm 3 (2 ^ (2 * n)),
              Nat.mul_assoc]
          _ = 2 ^ (2 * n) * (4 * start) := by rw [hStepEq]
          _ = 4 * 2 ^ (2 * n) * start := by
            rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ (2 * n)) 4]
      calc
        3 * 3 ^ n * target + 4 * 2 ^ (2 * n)
            = 3 * (3 ^ n * target + 2 ^ (2 * n)) + 2 ^ (2 * n) := by
              rw [Nat.mul_add, ← Nat.mul_assoc]
              omega
        _ = 3 * (2 ^ (2 * n) * mid + 3 ^ n) + 2 ^ (2 * n) := by rw [hMul]
        _ = (3 * (2 ^ (2 * n) * mid) + 2 ^ (2 * n)) + 3 * 3 ^ n := by
              rw [Nat.mul_add]
              omega
        _ = 4 * 2 ^ (2 * n) * start + 3 * 3 ^ n := by rw [key]

/-- **Red run identity** (`n` short shoots): `3^n * (target + 1) = 2^n * (start + 1)`. -/
theorem redRun_identity (n : Nat) :
    ∀ start target : Nat,
      followWord (List.replicate n SegmentStep.shortStep) start = some target →
      3 ^ n * target + 3 ^ n = 2 ^ n * start + 2 ^ n := by
  induction n with
  | zero =>
    intro start target h
    simp [followWord] at h
    subst h
    simp
  | succ n ih =>
    intro start target h
    rw [List.replicate_succ] at h
    simp only [followWord] at h
    cases hStep : applyStep SegmentStep.shortStep start with
    | none =>
      rw [hStep] at h
      simp at h
    | some mid =>
      rw [hStep] at h
      simp only [Option.bind_some] at h
      have hStepEq := applyStep_exact_eq SegmentStep.shortStep start mid hStep
      simp [stepMultiplier] at hStepEq
      have hRest := ih mid target h
      have hPow2 : 2 ^ (n + 1) = 2 * 2 ^ n := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have hPow3 : 3 ^ (n + 1) = 3 * 3 ^ n := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hPow2, hPow3]
      have hMul : 3 * (3 ^ n * target + 3 ^ n) = 3 * (2 ^ n * mid + 2 ^ n) :=
        congrArg (fun x => 3 * x) hRest
      have key : 3 * (2 ^ n * mid) + 3 * 2 ^ n = 2 * 2 ^ n * start + 2 * 2 ^ n := by
        calc
          3 * (2 ^ n * mid) + 3 * 2 ^ n = 2 ^ n * (3 * mid + 1) + 2 * 2 ^ n := by
            rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm 3 (2 ^ n), Nat.mul_assoc]
            omega
          _ = 2 ^ n * (2 * start) + 2 * 2 ^ n := by rw [hStepEq]
          _ = 2 * 2 ^ n * start + 2 * 2 ^ n := by
            rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ n) 2]
      calc
        3 * 3 ^ n * target + 3 * 3 ^ n = 3 * (3 ^ n * target + 3 ^ n) := by
          rw [Nat.mul_add, ← Nat.mul_assoc]
        _ = 3 * (2 ^ n * mid + 2 ^ n) := by rw [hMul]
        _ = 3 * (2 ^ n * mid) + 3 * 2 ^ n := by rw [Nat.mul_add]
        _ = 2 * 2 ^ n * start + 2 * 2 ^ n := key

/-- **Universal three-segment Bearer identity** (all `a, b, c`):
`3^(a+b+c) * bearer + 2^(2a+b+2c) + 2^(2c+1) * 3^(a+b)
   = 2^(2a+b+2c) * seed + 2^(b+2c+1) * 3^a + 3^(a+b+c)`. -/
theorem threeSeg_bearer_identity (a b c seed bearer : Nat)
    (hWalk : followWord (threeSegWord a b c) seed = some bearer) :
    3 ^ (a + b + c) * bearer + 2 ^ (2 * a + b + 2 * c) + 2 ^ (2 * c + 1) * 3 ^ (a + b)
      = 2 ^ (2 * a + b + 2 * c) * seed + 2 ^ (b + 2 * c + 1) * 3 ^ a + 3 ^ (a + b + c) := by
  -- split the walk into the three runs
  unfold threeSegWord at hWalk
  rw [List.append_assoc] at hWalk
  obtain ⟨mid1, hGreen1, hRest1⟩ := followWord_append_split hWalk
  obtain ⟨mid2, hRed, hGreen2⟩ := followWord_append_split hRest1
  have hG1 := greenRun_identity a seed mid1 hGreen1
  have hR := redRun_identity b mid1 mid2 hRed
  have hG2 := greenRun_identity c mid2 bearer hGreen2
  -- power bookkeeping
  have pA : 2 ^ (2 * a) = 4 ^ a := by
    rw [Nat.pow_mul]
  have pC : 2 ^ (2 * c) = 4 ^ c := by
    rw [Nat.pow_mul]
  have pD : 2 ^ (2 * a + b + 2 * c) = 4 ^ a * 2 ^ b * 4 ^ c := by
    rw [Nat.pow_add, Nat.pow_add, pA, pC]
  have pBC : 2 ^ (b + 2 * c + 1) = 2 * (2 ^ b * 4 ^ c) := by
    rw [Nat.pow_succ, Nat.pow_add, pC, Nat.mul_comm]
  have pC1 : 2 ^ (2 * c + 1) = 2 * 4 ^ c := by
    rw [Nat.pow_succ, pC, Nat.mul_comm]
  have qAB : 3 ^ (a + b) = 3 ^ a * 3 ^ b := Nat.pow_add 3 a b
  have qABC : 3 ^ (a + b + c) = 3 ^ a * 3 ^ b * 3 ^ c := by
    rw [Nat.pow_add, Nat.pow_add]
  have qBC : 3 ^ (b + c) = 3 ^ b * 3 ^ c := Nat.pow_add 3 b c
  rw [pA] at hG1
  rw [pC] at hG2
  rw [pD, pBC, pC1, qAB, qABC]
  -- Step A: combine red run and second green run.
  -- 3^(b+c) * bearer + 2 * 4^c * 3^b = 2^b * 4^c * mid1 + 2^b * 4^c + 3^b * 3^c
  have hA : 3 ^ b * 3 ^ c * bearer + 2 * 4 ^ c * 3 ^ b
      = 2 ^ b * 4 ^ c * mid1 + 2 ^ b * 4 ^ c + 3 ^ b * 3 ^ c := by
    have m1 : 3 ^ b * (3 ^ c * bearer + 4 ^ c) = 3 ^ b * (4 ^ c * mid2 + 3 ^ c) :=
      congrArg (fun x => 3 ^ b * x) hG2
    have m2 : 4 ^ c * (3 ^ b * mid2 + 3 ^ b) = 4 ^ c * (2 ^ b * mid1 + 2 ^ b) :=
      congrArg (fun x => 4 ^ c * x) hR
    simp only [Nat.mul_add] at m1 m2
    -- rearrange factors
    have r1 : 3 ^ b * (3 ^ c * bearer) = 3 ^ b * 3 ^ c * bearer := by rw [Nat.mul_assoc]
    have r2 : 3 ^ b * (4 ^ c * mid2) = 4 ^ c * (3 ^ b * mid2) := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (3 ^ b) (4 ^ c)]
    have r3 : 4 ^ c * (2 ^ b * mid1) = 2 ^ b * 4 ^ c * mid1 := by ac_rfl
    have r4 : 4 ^ c * 2 ^ b = 2 ^ b * 4 ^ c := Nat.mul_comm _ _
    have r5 : 4 ^ c * 3 ^ b = 3 ^ b * 4 ^ c := Nat.mul_comm _ _
    have r6 : 2 * 4 ^ c * 3 ^ b = 3 ^ b * 4 ^ c + 3 ^ b * 4 ^ c := by
      rw [Nat.mul_assoc, Nat.mul_comm (4 ^ c) (3 ^ b)]
      omega
    rw [r1, r2] at m1
    rw [r3, r4, r5] at m2
    omega
  -- Step B: multiply by 3^a and combine with the first green run.
  have m3 : 3 ^ a * (3 ^ b * 3 ^ c * bearer + 2 * 4 ^ c * 3 ^ b)
      = 3 ^ a * (2 ^ b * 4 ^ c * mid1 + 2 ^ b * 4 ^ c + 3 ^ b * 3 ^ c) :=
    congrArg (fun x => 3 ^ a * x) hA
  have m4 : 2 ^ b * 4 ^ c * (3 ^ a * mid1 + 4 ^ a) = 2 ^ b * 4 ^ c * (4 ^ a * seed + 3 ^ a) :=
    congrArg (fun x => 2 ^ b * 4 ^ c * x) hG1
  simp only [Nat.mul_add] at m3 m4
  have s1 : 3 ^ a * (3 ^ b * 3 ^ c * bearer) = 3 ^ a * 3 ^ b * 3 ^ c * bearer := by ac_rfl
  have s2 : 3 ^ a * (2 * 4 ^ c * 3 ^ b) = 2 * 4 ^ c * (3 ^ a * 3 ^ b) := by ac_rfl
  have s3 : 3 ^ a * (2 ^ b * 4 ^ c * mid1) = 2 ^ b * 4 ^ c * (3 ^ a * mid1) := by ac_rfl
  have s4 : 3 ^ a * (2 ^ b * 4 ^ c) = 2 ^ b * 4 ^ c * 3 ^ a := Nat.mul_comm _ _
  have s5 : 3 ^ a * (3 ^ b * 3 ^ c) = 3 ^ a * 3 ^ b * 3 ^ c := by rw [Nat.mul_assoc]
  have s6 : 2 ^ b * 4 ^ c * (4 ^ a * seed) = 4 ^ a * 2 ^ b * 4 ^ c * seed := by ac_rfl
  have s7 : 2 * (2 ^ b * 4 ^ c) * 3 ^ a = 2 ^ b * 4 ^ c * 3 ^ a + 2 ^ b * 4 ^ c * 3 ^ a := by
    rw [Nat.mul_assoc]
    omega
  have s8 : 2 ^ b * 4 ^ c * 4 ^ a = 4 ^ a * 2 ^ b * 4 ^ c := by ac_rfl
  rw [s1, s2, s3, s4, s5] at m3
  rw [s6, s8] at m4
  omega

/-- **Universal three-segment Created Seed identity** (all `a, b, c`):
`3^(a+b+c) * sprout bearer + threeSegConstPos a b c
   = 2^(2a+b+2c+2) * seed + threeSegConstNeg a b c`. -/
theorem threeSeg_createdSeed_identity (a b c seed bearer : Nat)
    (hWalk : followWord (threeSegWord a b c) seed = some bearer) :
    3 ^ (a + b + c) * sprout bearer + threeSegConstPos a b c
      = 2 ^ (2 * a + b + 2 * c + 2) * seed + threeSegConstNeg a b c := by
  have hB := threeSeg_bearer_identity a b c seed bearer hWalk
  have h4 : 4 * (3 ^ (a + b + c) * bearer + 2 ^ (2 * a + b + 2 * c) + 2 ^ (2 * c + 1) * 3 ^ (a + b))
      = 4 * (2 ^ (2 * a + b + 2 * c) * seed + 2 ^ (b + 2 * c + 1) * 3 ^ a + 3 ^ (a + b + c)) :=
    congrArg (fun x => 4 * x) hB
  simp only [Nat.mul_add] at h4
  have e1 : 2 * a + b + 2 * c + 2 = (2 * a + b + 2 * c) + 2 := by omega
  have e2 : 2 * c + 3 = (2 * c + 1) + 2 := by omega
  have e3 : b + 2 * c + 3 = (b + 2 * c + 1) + 2 := by omega
  have p1 : 2 ^ (2 * a + b + 2 * c + 2) = 4 * 2 ^ (2 * a + b + 2 * c) := by
    rw [e1, Nat.pow_add]; omega
  have p2 : 2 ^ (2 * c + 3) = 4 * 2 ^ (2 * c + 1) := by
    rw [e2, Nat.pow_add]; omega
  have p3 : 2 ^ (b + 2 * c + 3) = 4 * 2 ^ (b + 2 * c + 1) := by
    rw [e3, Nat.pow_add]; omega
  unfold threeSegConstPos threeSegConstNeg sprout
  rw [p1, p2, p3]
  have t1 : 3 ^ (a + b + c) * (4 * bearer + 1) = 4 * (3 ^ (a + b + c) * bearer) + 3 ^ (a + b + c) := by
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm (3 ^ (a + b + c)) 4, Nat.mul_assoc]
  have t2 : 4 * (2 ^ (2 * c + 1) * 3 ^ (a + b)) = 4 * 2 ^ (2 * c + 1) * 3 ^ (a + b) := by
    rw [Nat.mul_assoc]
  have t3 : 4 * (2 ^ (b + 2 * c + 1) * 3 ^ a) = 4 * 2 ^ (b + 2 * c + 1) * 3 ^ a := by
    rw [Nat.mul_assoc]
  have t4 : 4 * (2 ^ (2 * a + b + 2 * c) * seed) = 4 * 2 ^ (2 * a + b + 2 * c) * seed := by
    rw [Nat.mul_assoc]
  rw [t1]
  omega

/-! ## Part 2: Universal shrinking sealing of the three-segment green-start stand -/

theorem threeSegWord_ne_nil (a b c : Nat) (ha : a ≥ 1) : threeSegWord a b c ≠ [] := by
  intro h
  have hLen := threeSegWord_length a b c
  rw [h] at hLen
  simp at hLen
  omega

theorem threeSegWord_take_length (a b c : Nat) :
    (threeSegWord a b c).take (a + b + c) = threeSegWord a b c := by
  rw [← threeSegWord_length a b c]
  exact List.take_length

/-- In a shrinking three-segment green-start stand, the Created Seed is strictly below the
Starting Seed. -/
theorem threeSeg_shrinking_sprout_lt_seed (a b c seed bearer : Nat)
    (ha : a ≥ 1)
    (hWalk : followWord (threeSegWord a b c) seed = some bearer)
    (hShrink : 2 ^ (2 * a + b + 2 * c + 2) ≤ 3 ^ (a + b + c)) :
    sprout bearer < seed := by
  apply shrinking_prefix_sprout_lt_seed (threeSegWord a b c) seed bearer
    (threeSegWord_ne_nil a b c ha) hWalk
  rw [threeSegWord_totalDoublings, threeSegWord_length]
  exact hShrink

/-- **Universal shrinking sealing:** every shrinking three-segment green-start vine-tip scion
candidate is sealed, for every Starting Seed. -/
theorem threeSeg_shrinking_sealed (a b c seed : Nat)
    (hShrink : 2 ^ (2 * a + b + 2 * c + 2) ≤ 3 ^ (a + b + c)) :
    ¬ selfGrafting (threeSegWord a b c) seed (a + b + c) := by
  apply all_shrinking_scion_candidates_sealed
  rw [threeSegWord_take_length, threeSegWord_totalDoublings, threeSegWord_length]
  exact hShrink

/-! ## Part 3: Universal outgrowing Balance Point characterization -/

/-- Core comparison: the Created Seed identity rewritten with the slope. -/
theorem threeSeg_outgrowing_core (a b c seed bearer : Nat)
    (hOut : 2 ^ (2 * a + b + 2 * c + 2) > 3 ^ (a + b + c))
    (hWalk : followWord (threeSegWord a b c) seed = some bearer) :
    3 ^ (a + b + c) * sprout bearer + threeSegConstPos a b c
      = 3 ^ (a + b + c) * seed + (threeSegSlope a b c * seed + threeSegConstNeg a b c) := by
  have hId := threeSeg_createdSeed_identity a b c seed bearer hWalk
  have hSlope : threeSegSlope a b c + 3 ^ (a + b + c) = 2 ^ (2 * a + b + 2 * c + 2) := by
    unfold threeSegSlope
    omega
  rw [hId, ← hSlope, Nat.add_mul]
  omega

/-- Created Seed above Starting Seed exactly when the Starting Seed is above the Balance Point. -/
theorem threeSeg_outgrowing_createdSeed_gt_iff (a b c seed bearer : Nat)
    (hOut : 2 ^ (2 * a + b + 2 * c + 2) > 3 ^ (a + b + c))
    (hWalk : followWord (threeSegWord a b c) seed = some bearer) :
    sprout bearer > seed ↔
      threeSegConstPos a b c < threeSegSlope a b c * seed + threeSegConstNeg a b c := by
  have hCore := threeSeg_outgrowing_core a b c seed bearer hOut hWalk
  have hPowPos : 3 ^ (a + b + c) > 0 := Nat.pow_pos (by decide : 3 > 0)
  constructor
  · intro hGt
    have : 3 ^ (a + b + c) * sprout bearer > 3 ^ (a + b + c) * seed :=
      Nat.mul_lt_mul_of_pos_left hGt hPowPos
    omega
  · intro hBal
    have : 3 ^ (a + b + c) * sprout bearer > 3 ^ (a + b + c) * seed := by omega
    exact Nat.lt_of_mul_lt_mul_left this

/-- Created Seed below Starting Seed exactly when the Starting Seed is below the Balance Point. -/
theorem threeSeg_outgrowing_createdSeed_lt_iff (a b c seed bearer : Nat)
    (hOut : 2 ^ (2 * a + b + 2 * c + 2) > 3 ^ (a + b + c))
    (hWalk : followWord (threeSegWord a b c) seed = some bearer) :
    sprout bearer < seed ↔
      threeSegSlope a b c * seed + threeSegConstNeg a b c < threeSegConstPos a b c := by
  have hCore := threeSeg_outgrowing_core a b c seed bearer hOut hWalk
  have hPowPos : 3 ^ (a + b + c) > 0 := Nat.pow_pos (by decide : 3 > 0)
  constructor
  · intro hLt
    have : 3 ^ (a + b + c) * sprout bearer < 3 ^ (a + b + c) * seed :=
      Nat.mul_lt_mul_of_pos_left hLt hPowPos
    omega
  · intro hBal
    have : 3 ^ (a + b + c) * sprout bearer < 3 ^ (a + b + c) * seed := by omega
    exact Nat.lt_of_mul_lt_mul_left this

/-- Created Seed equals Starting Seed exactly when the Starting Seed sits on the Balance Point. -/
theorem threeSeg_outgrowing_createdSeed_eq_iff (a b c seed bearer : Nat)
    (hOut : 2 ^ (2 * a + b + 2 * c + 2) > 3 ^ (a + b + c))
    (hWalk : followWord (threeSegWord a b c) seed = some bearer) :
    sprout bearer = seed ↔
      threeSegSlope a b c * seed + threeSegConstNeg a b c = threeSegConstPos a b c := by
  have hCore := threeSeg_outgrowing_core a b c seed bearer hOut hWalk
  have hPowPos : 3 ^ (a + b + c) > 0 := Nat.pow_pos (by decide : 3 > 0)
  constructor
  · intro hEq
    rw [hEq] at hCore
    omega
  · intro hBal
    have : 3 ^ (a + b + c) * sprout bearer = 3 ^ (a + b + c) * seed := by omega
    exact Nat.eq_of_mul_eq_mul_left hPowPos this

/-- Both characterizations together. -/
theorem threeSeg_outgrowing_distance_eq (a b c seed bearer : Nat)
    (hOut : 2 ^ (2 * a + b + 2 * c + 2) > 3 ^ (a + b + c))
    (hWalk : followWord (threeSegWord a b c) seed = some bearer) :
    (sprout bearer > seed ↔
      threeSegConstPos a b c < threeSegSlope a b c * seed + threeSegConstNeg a b c) ∧
    (sprout bearer = seed ↔
      threeSegSlope a b c * seed + threeSegConstNeg a b c = threeSegConstPos a b c) :=
  ⟨threeSeg_outgrowing_createdSeed_gt_iff a b c seed bearer hOut hWalk,
   threeSeg_outgrowing_createdSeed_eq_iff a b c seed bearer hOut hWalk⟩

/-- Above the Balance Point, the Created Seed is strictly above the Starting Seed. -/
theorem threeSeg_outgrowing_sealed_above_balance (a b c seed bearer : Nat)
    (hOut : 2 ^ (2 * a + b + 2 * c + 2) > 3 ^ (a + b + c))
    (hWalk : followWord (threeSegWord a b c) seed = some bearer)
    (hAbove : threeSegConstPos a b c < threeSegSlope a b c * seed + threeSegConstNeg a b c) :
    sprout bearer > seed ∧ sprout bearer ≠ seed := by
  have hGt := (threeSeg_outgrowing_createdSeed_gt_iff a b c seed bearer hOut hWalk).mpr hAbove
  exact ⟨hGt, by omega⟩

/-- If the Created Seed differs from the Starting Seed on every successful walk to the vine-tip
bearer, the vine-tip scion candidate is sealed. -/
theorem threeSeg_sealed_of_createdSeed_ne (a b c seed : Nat)
    (hNe : ∀ bearer, followWord (threeSegWord a b c) seed = some bearer → sprout bearer ≠ seed) :
    ¬ selfGrafting (threeSegWord a b c) seed (a + b + c) := by
  intro hGraft
  rcases hGraft with ⟨_, _, bearer, hNode, hSprout⟩
  unfold nodeAtStep at hNode
  rw [threeSegWord_take_length] at hNode
  exact hNe bearer hNode hSprout

/-- **Non-integer Balance Point sealing:** if the Balance Point numerator is not divisible by the
slope, the Balance Point is not an integer and the outgrowing three-segment vine-tip scion
candidate is sealed for EVERY Starting Seed. -/
theorem threeSeg_outgrowing_nonintegral_balance_sealed (a b c : Nat)
    (hOut : 2 ^ (2 * a + b + 2 * c + 2) > 3 ^ (a + b + c))
    (hPosNeg : threeSegConstPos a b c ≥ threeSegConstNeg a b c)
    (hNonInt : threeSegBalanceNum a b c % threeSegSlope a b c ≠ 0) :
    ∀ seed, ¬ selfGrafting (threeSegWord a b c) seed (a + b + c) := by
  intro seed
  apply threeSeg_sealed_of_createdSeed_ne
  intro bearer hWalk hEq
  have hBal := (threeSeg_outgrowing_createdSeed_eq_iff a b c seed bearer hOut hWalk).mp hEq
  have hDvd : threeSegSlope a b c ∣ threeSegBalanceNum a b c := by
    refine ⟨seed, ?_⟩
    unfold threeSegBalanceNum
    omega
  exact hNonInt (Nat.dvd_iff_mod_eq_zero.mp hDvd)

/-- The Balance Point `threeSegBalanceNum / threeSegSlope` is not hit by any natural Starting Seed
when the numerator is not divisible by the slope. -/
theorem threeSeg_balance_not_natural (a b c seed : Nat)
    (hPosNeg : threeSegConstPos a b c ≥ threeSegConstNeg a b c)
    (hNonInt : threeSegBalanceNum a b c % threeSegSlope a b c ≠ 0) :
    threeSegSlope a b c * seed + threeSegConstNeg a b c ≠ threeSegConstPos a b c := by
  intro hEq
  have hDvd : threeSegSlope a b c ∣ threeSegBalanceNum a b c := by
    refine ⟨seed, ?_⟩
    unfold threeSegBalanceNum
    omega
  exact hNonInt (Nat.dvd_iff_mod_eq_zero.mp hDvd)

/-! ## Part 4: All ten Tier 1 and Tier 2 boundary columns

For each boundary column `(a, b, c)`:
- the column is outgrowing, the Balance Point numerator is at least the side constant,
  and the numerator is not divisible by the slope, so the Balance Point is not an integer
  and the vine-tip scion candidate is sealed for EVERY Starting Seed;
- every Starting Seed at or above the Balance Point floor (the smallest natural number above
  the Balance Point) has its Created Seed strictly above it, whenever the walk reaches the
  vine-tip bearer;
- the exact `m = 0` shape-matched Starting Seed `E0` does reach its vine-tip bearer, and its
  Created Seed is strictly above it (strictly positive Distance).
-/

/-- Above the Balance Point floor, the Starting Seed is above the Balance Point. -/
theorem threeSeg_above_floor (a b c seed floor : Nat)
    (hFloor : threeSegBalanceNum a b c < threeSegSlope a b c * floor)
    (hPosNeg : threeSegConstPos a b c ≥ threeSegConstNeg a b c)
    (hSeed : seed ≥ floor) :
    threeSegConstPos a b c < threeSegSlope a b c * seed + threeSegConstNeg a b c := by
  have hMono : threeSegSlope a b c * floor ≤ threeSegSlope a b c * seed :=
    Nat.mul_le_mul_left _ hSeed
  unfold threeSegBalanceNum at hFloor
  omega

/-! ### Tier 1 boundary column `G1 R4 G1` -/

theorem threeSeg_g1r4g1_outgrowing : 2 ^ (2 * 1 + 4 + 2 * 1 + 2) > 3 ^ (1 + 4 + 1) := by
  decide

theorem threeSeg_g1r4g1_constPos_ge_constNeg : threeSegConstPos 1 4 1 ≥ threeSegConstNeg 1 4 1 := by
  decide

/-- The Balance Point of `G1 R4 G1` is not an integer. -/
theorem threeSeg_g1r4g1_balance_nonintegral : threeSegBalanceNum 1 4 1 % threeSegSlope 1 4 1 ≠ 0 := by
  decide

/-- `G1 R4 G1`: the vine-tip scion candidate is sealed for every Starting Seed. -/
theorem threeSeg_g1r4g1_sealed (seed : Nat) :
    ¬ selfGrafting (threeSegWord 1 4 1) seed (1 + 4 + 1) :=
  threeSeg_outgrowing_nonintegral_balance_sealed 1 4 1 threeSeg_g1r4g1_outgrowing
    threeSeg_g1r4g1_constPos_ge_constNeg threeSeg_g1r4g1_balance_nonintegral seed

theorem threeSeg_g1r4g1_floor : threeSegBalanceNum 1 4 1 < threeSegSlope 1 4 1 * 13 := by
  decide

/-- `G1 R4 G1`: every Starting Seed `≥ 13` that reaches its vine-tip bearer has its
Created Seed strictly above it. -/
theorem threeSeg_g1r4g1_createdSeed_gt_of_floor (seed bearer : Nat)
    (hSeed : seed ≥ 13)
    (hWalk : followWord (threeSegWord 1 4 1) seed = some bearer) :
    sprout bearer > seed :=
  (threeSeg_outgrowing_createdSeed_gt_iff 1 4 1 seed bearer threeSeg_g1r4g1_outgrowing hWalk).mpr
    (threeSeg_above_floor 1 4 1 seed 13 threeSeg_g1r4g1_floor
      threeSeg_g1r4g1_constPos_ge_constNeg hSeed)

/-- `G1 R4 G1`: the `m = 0` shape-matched Starting Seed `12495181` reaches its vine-tip bearer. -/
theorem threeSeg_g1r4g1_shapeMatched_walk :
    followWord (threeSegWord 1 4 1) 12495181 = some 4387881 := by
  decide

theorem threeSeg_g1r4g1_shapeMatched_reaches :
    ∃ bearer, followWord (threeSegWord 1 4 1) 12495181 = some bearer :=
  ⟨4387881, threeSeg_g1r4g1_shapeMatched_walk⟩

/-- `G1 R4 G1`: at the `m = 0` shape-matched Starting Seed `12495181`, the Created Seed is
strictly above the Starting Seed (strictly positive Distance). -/
theorem threeSeg_g1r4g1_shapeMatched_createdSeed_gt (bearer : Nat)
    (hWalk : followWord (threeSegWord 1 4 1) 12495181 = some bearer) :
    sprout bearer > 12495181 :=
  threeSeg_g1r4g1_createdSeed_gt_of_floor 12495181 bearer (by decide) hWalk

/-! ### Tier 1 boundary column `G1 R5 G2` -/

theorem threeSeg_g1r5g2_outgrowing : 2 ^ (2 * 1 + 5 + 2 * 2 + 2) > 3 ^ (1 + 5 + 2) := by
  decide

theorem threeSeg_g1r5g2_constPos_ge_constNeg : threeSegConstPos 1 5 2 ≥ threeSegConstNeg 1 5 2 := by
  decide

/-- The Balance Point of `G1 R5 G2` is not an integer. -/
theorem threeSeg_g1r5g2_balance_nonintegral : threeSegBalanceNum 1 5 2 % threeSegSlope 1 5 2 ≠ 0 := by
  decide

/-- `G1 R5 G2`: the vine-tip scion candidate is sealed for every Starting Seed. -/
theorem threeSeg_g1r5g2_sealed (seed : Nat) :
    ¬ selfGrafting (threeSegWord 1 5 2) seed (1 + 5 + 2) :=
  threeSeg_outgrowing_nonintegral_balance_sealed 1 5 2 threeSeg_g1r5g2_outgrowing
    threeSeg_g1r5g2_constPos_ge_constNeg threeSeg_g1r5g2_balance_nonintegral seed

theorem threeSeg_g1r5g2_floor : threeSegBalanceNum 1 5 2 < threeSegSlope 1 5 2 * 35 := by
  decide

/-- `G1 R5 G2`: every Starting Seed `≥ 35` that reaches its vine-tip bearer has its
Created Seed strictly above it. -/
theorem threeSeg_g1r5g2_createdSeed_gt_of_floor (seed bearer : Nat)
    (hSeed : seed ≥ 35)
    (hWalk : followWord (threeSegWord 1 5 2) seed = some bearer) :
    sprout bearer > seed :=
  (threeSeg_outgrowing_createdSeed_gt_iff 1 5 2 seed bearer threeSeg_g1r5g2_outgrowing hWalk).mpr
    (threeSeg_above_floor 1 5 2 seed 35 threeSeg_g1r5g2_floor
      threeSeg_g1r5g2_constPos_ge_constNeg hSeed)

/-- `G1 R5 G2`: the `m = 0` shape-matched Starting Seed `535880245` reaches its vine-tip bearer. -/
theorem threeSeg_g1r5g2_shapeMatched_walk :
    followWord (threeSegWord 1 5 2) 535880245 = some 167273697 := by
  decide

theorem threeSeg_g1r5g2_shapeMatched_reaches :
    ∃ bearer, followWord (threeSegWord 1 5 2) 535880245 = some bearer :=
  ⟨167273697, threeSeg_g1r5g2_shapeMatched_walk⟩

/-- `G1 R5 G2`: at the `m = 0` shape-matched Starting Seed `535880245`, the Created Seed is
strictly above the Starting Seed (strictly positive Distance). -/
theorem threeSeg_g1r5g2_shapeMatched_createdSeed_gt (bearer : Nat)
    (hWalk : followWord (threeSegWord 1 5 2) 535880245 = some bearer) :
    sprout bearer > 535880245 :=
  threeSeg_g1r5g2_createdSeed_gt_of_floor 535880245 bearer (by decide) hWalk

/-! ### Tier 1 boundary column `G1 R6 G3` -/

theorem threeSeg_g1r6g3_outgrowing : 2 ^ (2 * 1 + 6 + 2 * 3 + 2) > 3 ^ (1 + 6 + 3) := by
  decide

theorem threeSeg_g1r6g3_constPos_ge_constNeg : threeSegConstPos 1 6 3 ≥ threeSegConstNeg 1 6 3 := by
  decide

/-- The Balance Point of `G1 R6 G3` is not an integer. -/
theorem threeSeg_g1r6g3_balance_nonintegral : threeSegBalanceNum 1 6 3 % threeSegSlope 1 6 3 ≠ 0 := by
  decide

/-- `G1 R6 G3`: the vine-tip scion candidate is sealed for every Starting Seed. -/
theorem threeSeg_g1r6g3_sealed (seed : Nat) :
    ¬ selfGrafting (threeSegWord 1 6 3) seed (1 + 6 + 3) :=
  threeSeg_outgrowing_nonintegral_balance_sealed 1 6 3 threeSeg_g1r6g3_outgrowing
    threeSeg_g1r6g3_constPos_ge_constNeg threeSeg_g1r6g3_balance_nonintegral seed

theorem threeSeg_g1r6g3_floor : threeSegBalanceNum 1 6 3 < threeSegSlope 1 6 3 * 123 := by
  decide

/-- `G1 R6 G3`: every Starting Seed `≥ 123` that reaches its vine-tip bearer has its
Created Seed strictly above it. -/
theorem threeSeg_g1r6g3_createdSeed_gt_of_floor (seed bearer : Nat)
    (hSeed : seed ≥ 123)
    (hWalk : followWord (threeSegWord 1 6 3) seed = some bearer) :
    sprout bearer > seed :=
  (threeSeg_outgrowing_createdSeed_gt_iff 1 6 3 seed bearer threeSeg_g1r6g3_outgrowing hWalk).mpr
    (threeSeg_above_floor 1 6 3 seed 123 threeSeg_g1r6g3_floor
      threeSeg_g1r6g3_constPos_ge_constNeg hSeed)

/-- `G1 R6 G3`: the `m = 0` shape-matched Starting Seed `15105995005` reaches its vine-tip bearer. -/
theorem threeSeg_g1r6g3_shapeMatched_walk :
    followWord (threeSegWord 1 6 3) 15105995005 = some 4191377025 := by
  decide

theorem threeSeg_g1r6g3_shapeMatched_reaches :
    ∃ bearer, followWord (threeSegWord 1 6 3) 15105995005 = some bearer :=
  ⟨4191377025, threeSeg_g1r6g3_shapeMatched_walk⟩

/-- `G1 R6 G3`: at the `m = 0` shape-matched Starting Seed `15105995005`, the Created Seed is
strictly above the Starting Seed (strictly positive Distance). -/
theorem threeSeg_g1r6g3_shapeMatched_createdSeed_gt (bearer : Nat)
    (hWalk : followWord (threeSegWord 1 6 3) 15105995005 = some bearer) :
    sprout bearer > 15105995005 :=
  threeSeg_g1r6g3_createdSeed_gt_of_floor 15105995005 bearer (by decide) hWalk

/-! ### Tier 1 boundary column `G1 R6 G4` -/

theorem threeSeg_g1r6g4_outgrowing : 2 ^ (2 * 1 + 6 + 2 * 4 + 2) > 3 ^ (1 + 6 + 4) := by
  decide

theorem threeSeg_g1r6g4_constPos_ge_constNeg : threeSegConstPos 1 6 4 ≥ threeSegConstNeg 1 6 4 := by
  decide

/-- The Balance Point of `G1 R6 G4` is not an integer. -/
theorem threeSeg_g1r6g4_balance_nonintegral : threeSegBalanceNum 1 6 4 % threeSegSlope 1 6 4 ≠ 0 := by
  decide

/-- `G1 R6 G4`: the vine-tip scion candidate is sealed for every Starting Seed. -/
theorem threeSeg_g1r6g4_sealed (seed : Nat) :
    ¬ selfGrafting (threeSegWord 1 6 4) seed (1 + 6 + 4) :=
  threeSeg_outgrowing_nonintegral_balance_sealed 1 6 4 threeSeg_g1r6g4_outgrowing
    threeSeg_g1r6g4_constPos_ge_constNeg threeSeg_g1r6g4_balance_nonintegral seed

theorem threeSeg_g1r6g4_floor : threeSegBalanceNum 1 6 4 < threeSegSlope 1 6 4 * 41 := by
  decide

/-- `G1 R6 G4`: every Starting Seed `≥ 41` that reaches its vine-tip bearer has its
Created Seed strictly above it. -/
theorem threeSeg_g1r6g4_createdSeed_gt_of_floor (seed bearer : Nat)
    (hSeed : seed ≥ 41)
    (hWalk : followWord (threeSegWord 1 6 4) seed = some bearer) :
    sprout bearer > seed :=
  (threeSeg_outgrowing_createdSeed_gt_iff 1 6 4 seed bearer threeSeg_g1r6g4_outgrowing hWalk).mpr
    (threeSeg_above_floor 1 6 4 seed 41 threeSeg_g1r6g4_floor
      threeSeg_g1r6g4_constPos_ge_constNeg hSeed)

/-- `G1 R6 G4`: the `m = 0` shape-matched Starting Seed `217737598621` reaches its vine-tip bearer. -/
theorem threeSeg_g1r6g4_shapeMatched_walk :
    followWord (threeSegWord 1 6 4) 217737598621 = some 80552599041 := by
  decide

theorem threeSeg_g1r6g4_shapeMatched_reaches :
    ∃ bearer, followWord (threeSegWord 1 6 4) 217737598621 = some bearer :=
  ⟨80552599041, threeSeg_g1r6g4_shapeMatched_walk⟩

/-- `G1 R6 G4`: at the `m = 0` shape-matched Starting Seed `217737598621`, the Created Seed is
strictly above the Starting Seed (strictly positive Distance). -/
theorem threeSeg_g1r6g4_shapeMatched_createdSeed_gt (bearer : Nat)
    (hWalk : followWord (threeSegWord 1 6 4) 217737598621 = some bearer) :
    sprout bearer > 217737598621 :=
  threeSeg_g1r6g4_createdSeed_gt_of_floor 217737598621 bearer (by decide) hWalk

/-! ### Tier 1 boundary column `G1 R7 G5` -/

theorem threeSeg_g1r7g5_outgrowing : 2 ^ (2 * 1 + 7 + 2 * 5 + 2) > 3 ^ (1 + 7 + 5) := by
  decide

theorem threeSeg_g1r7g5_constPos_ge_constNeg : threeSegConstPos 1 7 5 ≥ threeSegConstNeg 1 7 5 := by
  decide

/-- The Balance Point of `G1 R7 G5` is not an integer. -/
theorem threeSeg_g1r7g5_balance_nonintegral : threeSegBalanceNum 1 7 5 % threeSegSlope 1 7 5 ≠ 0 := by
  decide

/-- `G1 R7 G5`: the vine-tip scion candidate is sealed for every Starting Seed. -/
theorem threeSeg_g1r7g5_sealed (seed : Nat) :
    ¬ selfGrafting (threeSegWord 1 7 5) seed (1 + 7 + 5) :=
  threeSeg_outgrowing_nonintegral_balance_sealed 1 7 5 threeSeg_g1r7g5_outgrowing
    threeSeg_g1r7g5_constPos_ge_constNeg threeSeg_g1r7g5_balance_nonintegral seed

theorem threeSeg_g1r7g5_floor : threeSegBalanceNum 1 7 5 < threeSegSlope 1 7 5 * 89 := by
  decide

/-- `G1 R7 G5`: every Starting Seed `≥ 89` that reaches its vine-tip bearer has its
Created Seed strictly above it. -/
theorem threeSeg_g1r7g5_createdSeed_gt_of_floor (seed bearer : Nat)
    (hSeed : seed ≥ 89)
    (hWalk : followWord (threeSegWord 1 7 5) seed = some bearer) :
    sprout bearer > seed :=
  (threeSeg_outgrowing_createdSeed_gt_iff 1 7 5 seed bearer threeSeg_g1r7g5_outgrowing hWalk).mpr
    (threeSeg_above_floor 1 7 5 seed 89 threeSeg_g1r7g5_floor
      threeSeg_g1r7g5_constPos_ge_constNeg hSeed)

/-- `G1 R7 G5`: the `m = 0` shape-matched Starting Seed `53446471226869` reaches its vine-tip bearer. -/
theorem threeSeg_g1r7g5_shapeMatched_walk :
    followWord (threeSegWord 1 7 5) 53446471226869 = some 17575700473857 := by
  decide

theorem threeSeg_g1r7g5_shapeMatched_reaches :
    ∃ bearer, followWord (threeSegWord 1 7 5) 53446471226869 = some bearer :=
  ⟨17575700473857, threeSeg_g1r7g5_shapeMatched_walk⟩

/-- `G1 R7 G5`: at the `m = 0` shape-matched Starting Seed `53446471226869`, the Created Seed is
strictly above the Starting Seed (strictly positive Distance). -/
theorem threeSeg_g1r7g5_shapeMatched_createdSeed_gt (bearer : Nat)
    (hWalk : followWord (threeSegWord 1 7 5) 53446471226869 = some bearer) :
    sprout bearer > 53446471226869 :=
  threeSeg_g1r7g5_createdSeed_gt_of_floor 53446471226869 bearer (by decide) hWalk

/-! ### Tier 2 boundary column `G2 R5 G1` -/

theorem threeSeg_g2r5g1_outgrowing : 2 ^ (2 * 2 + 5 + 2 * 1 + 2) > 3 ^ (2 + 5 + 1) := by
  decide

theorem threeSeg_g2r5g1_constPos_ge_constNeg : threeSegConstPos 2 5 1 ≥ threeSegConstNeg 2 5 1 := by
  decide

/-- The Balance Point of `G2 R5 G1` is not an integer. -/
theorem threeSeg_g2r5g1_balance_nonintegral : threeSegBalanceNum 2 5 1 % threeSegSlope 2 5 1 ≠ 0 := by
  decide

/-- `G2 R5 G1`: the vine-tip scion candidate is sealed for every Starting Seed. -/
theorem threeSeg_g2r5g1_sealed (seed : Nat) :
    ¬ selfGrafting (threeSegWord 2 5 1) seed (2 + 5 + 1) :=
  threeSeg_outgrowing_nonintegral_balance_sealed 2 5 1 threeSeg_g2r5g1_outgrowing
    threeSeg_g2r5g1_constPos_ge_constNeg threeSeg_g2r5g1_balance_nonintegral seed

theorem threeSeg_g2r5g1_floor : threeSegBalanceNum 2 5 1 < threeSegSlope 2 5 1 * 23 := by
  decide

/-- `G2 R5 G1`: every Starting Seed `≥ 23` that reaches its vine-tip bearer has its
Created Seed strictly above it. -/
theorem threeSeg_g2r5g1_createdSeed_gt_of_floor (seed bearer : Nat)
    (hSeed : seed ≥ 23)
    (hWalk : followWord (threeSegWord 2 5 1) seed = some bearer) :
    sprout bearer > seed :=
  (threeSeg_outgrowing_createdSeed_gt_iff 2 5 1 seed bearer threeSeg_g2r5g1_outgrowing hWalk).mpr
    (threeSeg_above_floor 2 5 1 seed 23 threeSeg_g2r5g1_floor
      threeSeg_g2r5g1_constPos_ge_constNeg hSeed)

/-- `G2 R5 G1`: the `m = 0` shape-matched Starting Seed `975479365` reaches its vine-tip bearer. -/
theorem threeSeg_g2r5g1_shapeMatched_walk :
    followWord (threeSegWord 2 5 1) 975479365 = some 304493481 := by
  decide

theorem threeSeg_g2r5g1_shapeMatched_reaches :
    ∃ bearer, followWord (threeSegWord 2 5 1) 975479365 = some bearer :=
  ⟨304493481, threeSeg_g2r5g1_shapeMatched_walk⟩

/-- `G2 R5 G1`: at the `m = 0` shape-matched Starting Seed `975479365`, the Created Seed is
strictly above the Starting Seed (strictly positive Distance). -/
theorem threeSeg_g2r5g1_shapeMatched_createdSeed_gt (bearer : Nat)
    (hWalk : followWord (threeSegWord 2 5 1) 975479365 = some bearer) :
    sprout bearer > 975479365 :=
  threeSeg_g2r5g1_createdSeed_gt_of_floor 975479365 bearer (by decide) hWalk

/-! ### Tier 2 boundary column `G2 R6 G2` -/

theorem threeSeg_g2r6g2_outgrowing : 2 ^ (2 * 2 + 6 + 2 * 2 + 2) > 3 ^ (2 + 6 + 2) := by
  decide

theorem threeSeg_g2r6g2_constPos_ge_constNeg : threeSegConstPos 2 6 2 ≥ threeSegConstNeg 2 6 2 := by
  decide

/-- The Balance Point of `G2 R6 G2` is not an integer. -/
theorem threeSeg_g2r6g2_balance_nonintegral : threeSegBalanceNum 2 6 2 % threeSegSlope 2 6 2 ≠ 0 := by
  decide

/-- `G2 R6 G2`: the vine-tip scion candidate is sealed for every Starting Seed. -/
theorem threeSeg_g2r6g2_sealed (seed : Nat) :
    ¬ selfGrafting (threeSegWord 2 6 2) seed (2 + 6 + 2) :=
  threeSeg_outgrowing_nonintegral_balance_sealed 2 6 2 threeSeg_g2r6g2_outgrowing
    threeSeg_g2r6g2_constPos_ge_constNeg threeSeg_g2r6g2_balance_nonintegral seed

theorem threeSeg_g2r6g2_floor : threeSegBalanceNum 2 6 2 < threeSegSlope 2 6 2 * 83 := by
  decide

/-- `G2 R6 G2`: every Starting Seed `≥ 83` that reaches its vine-tip bearer has its
Created Seed strictly above it. -/
theorem threeSeg_g2r6g2_createdSeed_gt_of_floor (seed bearer : Nat)
    (hSeed : seed ≥ 83)
    (hWalk : followWord (threeSegWord 2 6 2) seed = some bearer) :
    sprout bearer > seed :=
  (threeSeg_outgrowing_createdSeed_gt_iff 2 6 2 seed bearer threeSeg_g2r6g2_outgrowing hWalk).mpr
    (threeSeg_above_floor 2 6 2 seed 83 threeSeg_g2r6g2_floor
      threeSeg_g2r6g2_constPos_ge_constNeg hSeed)

/-- `G2 R6 G2`: the `m = 0` shape-matched Starting Seed `53574036589` reaches its vine-tip bearer. -/
theorem threeSeg_g2r6g2_shapeMatched_walk :
    followWord (threeSegWord 2 6 2) 53574036589 = some 14864892129 := by
  decide

theorem threeSeg_g2r6g2_shapeMatched_reaches :
    ∃ bearer, followWord (threeSegWord 2 6 2) 53574036589 = some bearer :=
  ⟨14864892129, threeSeg_g2r6g2_shapeMatched_walk⟩

/-- `G2 R6 G2`: at the `m = 0` shape-matched Starting Seed `53574036589`, the Created Seed is
strictly above the Starting Seed (strictly positive Distance). -/
theorem threeSeg_g2r6g2_shapeMatched_createdSeed_gt (bearer : Nat)
    (hWalk : followWord (threeSegWord 2 6 2) 53574036589 = some bearer) :
    sprout bearer > 53574036589 :=
  threeSeg_g2r6g2_createdSeed_gt_of_floor 53574036589 bearer (by decide) hWalk

/-! ### Tier 2 boundary column `G2 R6 G3` -/

theorem threeSeg_g2r6g3_outgrowing : 2 ^ (2 * 2 + 6 + 2 * 3 + 2) > 3 ^ (2 + 6 + 3) := by
  decide

theorem threeSeg_g2r6g3_constPos_ge_constNeg : threeSegConstPos 2 6 3 ≥ threeSegConstNeg 2 6 3 := by
  decide

/-- The Balance Point of `G2 R6 G3` is not an integer. -/
theorem threeSeg_g2r6g3_balance_nonintegral : threeSegBalanceNum 2 6 3 % threeSegSlope 2 6 3 ≠ 0 := by
  decide

/-- `G2 R6 G3`: the vine-tip scion candidate is sealed for every Starting Seed. -/
theorem threeSeg_g2r6g3_sealed (seed : Nat) :
    ¬ selfGrafting (threeSegWord 2 6 3) seed (2 + 6 + 3) :=
  threeSeg_outgrowing_nonintegral_balance_sealed 2 6 3 threeSeg_g2r6g3_outgrowing
    threeSeg_g2r6g3_constPos_ge_constNeg threeSeg_g2r6g3_balance_nonintegral seed

theorem threeSeg_g2r6g3_floor : threeSegBalanceNum 2 6 3 < threeSegSlope 2 6 3 * 29 := by
  decide

/-- `G2 R6 G3`: every Starting Seed `≥ 29` that reaches its vine-tip bearer has its
Created Seed strictly above it. -/
theorem threeSeg_g2r6g3_createdSeed_gt_of_floor (seed bearer : Nat)
    (hSeed : seed ≥ 29)
    (hWalk : followWord (threeSegWord 2 6 3) seed = some bearer) :
    sprout bearer > seed :=
  (threeSeg_outgrowing_createdSeed_gt_iff 2 6 3 seed bearer threeSeg_g2r6g3_outgrowing hWalk).mpr
    (threeSeg_above_floor 2 6 3 seed 29 threeSeg_g2r6g3_floor
      threeSeg_g2r6g3_constPos_ge_constNeg hSeed)

/-- `G2 R6 G3`: the `m = 0` shape-matched Starting Seed `166220632909` reaches its vine-tip bearer. -/
theorem threeSeg_g2r6g3_shapeMatched_walk :
    followWord (threeSegWord 2 6 3) 166220632909 = some 61493761665 := by
  decide

theorem threeSeg_g2r6g3_shapeMatched_reaches :
    ∃ bearer, followWord (threeSegWord 2 6 3) 166220632909 = some bearer :=
  ⟨61493761665, threeSeg_g2r6g3_shapeMatched_walk⟩

/-- `G2 R6 G3`: at the `m = 0` shape-matched Starting Seed `166220632909`, the Created Seed is
strictly above the Starting Seed (strictly positive Distance). -/
theorem threeSeg_g2r6g3_shapeMatched_createdSeed_gt (bearer : Nat)
    (hWalk : followWord (threeSegWord 2 6 3) 166220632909 = some bearer) :
    sprout bearer > 166220632909 :=
  threeSeg_g2r6g3_createdSeed_gt_of_floor 166220632909 bearer (by decide) hWalk

/-! ### Tier 2 boundary column `G2 R7 G4` -/

theorem threeSeg_g2r7g4_outgrowing : 2 ^ (2 * 2 + 7 + 2 * 4 + 2) > 3 ^ (2 + 7 + 4) := by
  decide

theorem threeSeg_g2r7g4_constPos_ge_constNeg : threeSegConstPos 2 7 4 ≥ threeSegConstNeg 2 7 4 := by
  decide

/-- The Balance Point of `G2 R7 G4` is not an integer. -/
theorem threeSeg_g2r7g4_balance_nonintegral : threeSegBalanceNum 2 7 4 % threeSegSlope 2 7 4 ≠ 0 := by
  decide

/-- `G2 R7 G4`: the vine-tip scion candidate is sealed for every Starting Seed. -/
theorem threeSeg_g2r7g4_sealed (seed : Nat) :
    ¬ selfGrafting (threeSegWord 2 7 4) seed (2 + 7 + 4) :=
  threeSeg_outgrowing_nonintegral_balance_sealed 2 7 4 threeSeg_g2r7g4_outgrowing
    threeSeg_g2r7g4_constPos_ge_constNeg threeSeg_g2r7g4_balance_nonintegral seed

theorem threeSeg_g2r7g4_floor : threeSegBalanceNum 2 7 4 < threeSegSlope 2 7 4 * 64 := by
  decide

/-- `G2 R7 G4`: every Starting Seed `≥ 64` that reaches its vine-tip bearer has its
Created Seed strictly above it. -/
theorem threeSeg_g2r7g4_createdSeed_gt_of_floor (seed bearer : Nat)
    (hSeed : seed ≥ 64)
    (hWalk : followWord (threeSegWord 2 7 4) seed = some bearer) :
    sprout bearer > seed :=
  (threeSeg_outgrowing_createdSeed_gt_iff 2 7 4 seed bearer threeSeg_g2r7g4_outgrowing hWalk).mpr
    (threeSeg_above_floor 2 7 4 seed 64 threeSeg_g2r7g4_floor
      threeSeg_g2r7g4_constPos_ge_constNeg hSeed)

/-- `G2 R7 G4`: the `m = 0` shape-matched Starting Seed `57916500023701` reaches its vine-tip bearer. -/
theorem threeSeg_g2r7g4_shapeMatched_walk :
    followWord (threeSegWord 2 7 4) 57916500023701 = some 19045655092737 := by
  decide

theorem threeSeg_g2r7g4_shapeMatched_reaches :
    ∃ bearer, followWord (threeSegWord 2 7 4) 57916500023701 = some bearer :=
  ⟨19045655092737, threeSeg_g2r7g4_shapeMatched_walk⟩

/-- `G2 R7 G4`: at the `m = 0` shape-matched Starting Seed `57916500023701`, the Created Seed is
strictly above the Starting Seed (strictly positive Distance). -/
theorem threeSeg_g2r7g4_shapeMatched_createdSeed_gt (bearer : Nat)
    (hWalk : followWord (threeSegWord 2 7 4) 57916500023701 = some bearer) :
    sprout bearer > 57916500023701 :=
  threeSeg_g2r7g4_createdSeed_gt_of_floor 57916500023701 bearer (by decide) hWalk

/-! ### Tier 2 boundary column `G2 R8 G5` -/

theorem threeSeg_g2r8g5_outgrowing : 2 ^ (2 * 2 + 8 + 2 * 5 + 2) > 3 ^ (2 + 8 + 5) := by
  decide

theorem threeSeg_g2r8g5_constPos_ge_constNeg : threeSegConstPos 2 8 5 ≥ threeSegConstNeg 2 8 5 := by
  decide

/-- The Balance Point of `G2 R8 G5` is not an integer. -/
theorem threeSeg_g2r8g5_balance_nonintegral : threeSegBalanceNum 2 8 5 % threeSegSlope 2 8 5 ≠ 0 := by
  decide

/-- `G2 R8 G5`: the vine-tip scion candidate is sealed for every Starting Seed. -/
theorem threeSeg_g2r8g5_sealed (seed : Nat) :
    ¬ selfGrafting (threeSegWord 2 8 5) seed (2 + 8 + 5) :=
  threeSeg_outgrowing_nonintegral_balance_sealed 2 8 5 threeSeg_g2r8g5_outgrowing
    threeSeg_g2r8g5_constPos_ge_constNeg threeSeg_g2r8g5_balance_nonintegral seed

theorem threeSeg_g2r8g5_floor : threeSegBalanceNum 2 8 5 < threeSegSlope 2 8 5 * 169 := by
  decide

/-- `G2 R8 G5`: every Starting Seed `≥ 169` that reaches its vine-tip bearer has its
Created Seed strictly above it. -/
theorem threeSeg_g2r8g5_createdSeed_gt_of_floor (seed bearer : Nat)
    (hSeed : seed ≥ 169)
    (hWalk : followWord (threeSegWord 2 8 5) seed = some bearer) :
    sprout bearer > seed :=
  (threeSeg_outgrowing_createdSeed_gt_iff 2 8 5 seed bearer threeSeg_g2r8g5_outgrowing hWalk).mpr
    (threeSeg_above_floor 2 8 5 seed 169 threeSeg_g2r8g5_floor
      threeSeg_g2r8g5_constPos_ge_constNeg hSeed)

/-- `G2 R8 G5`: the `m = 0` shape-matched Starting Seed `4166286367231117` reaches its vine-tip bearer. -/
theorem threeSeg_g2r8g5_shapeMatched_walk :
    followWord (threeSegWord 2 8 5) 4166286367231117 = some 1217839907612673 := by
  decide

theorem threeSeg_g2r8g5_shapeMatched_reaches :
    ∃ bearer, followWord (threeSegWord 2 8 5) 4166286367231117 = some bearer :=
  ⟨1217839907612673, threeSeg_g2r8g5_shapeMatched_walk⟩

/-- `G2 R8 G5`: at the `m = 0` shape-matched Starting Seed `4166286367231117`, the Created Seed is
strictly above the Starting Seed (strictly positive Distance). -/
theorem threeSeg_g2r8g5_shapeMatched_createdSeed_gt (bearer : Nat)
    (hWalk : followWord (threeSegWord 2 8 5) 4166286367231117 = some bearer) :
    sprout bearer > 4166286367231117 :=
  threeSeg_g2r8g5_createdSeed_gt_of_floor 4166286367231117 bearer (by decide) hWalk


/-! ## Part 5: Complete elementary reduction, small doubling-count closure, and master sealing

Write `m = 2 * a + b + 2 * c + 2` (total doublings plus two) and `n = a + b + c` (shoot count).
The slope is `threeSegSlope a b c = 2 ^ m - 3 ^ n`.

The reduced factor `threeSegReducedFactor a c = 4 ^ (a + c + 1) - 3 ^ c * (2 * 4 ^ a + 3 ^ a)`
does not depend on `b`. Whenever a positive Starting Seed sits on the Balance Point of an
outgrowing three-segment green-start stand, the slope divides the reduced factor. Since the
reduced factor is positive and smaller than `2 ^ (2 * a + 2 * c + 2)`, the slope is a small gap:
`2 ^ m - 3 ^ n < 2 ^ (2 * a + 2 * c + 2)`.

That small gap forces `m ≥ 10` and `(2 ^ m - 3 ^ n) ^ 4 < 2 ^ (3 * m)`. For every doubling count
from 10 to 27 this is impossible by a direct finite check, and above 27 it is excluded by
Ellison's published 1971 power-gap bound, passed here as an explicit hypothesis
(`EllisonPowerGapBound`) rather than declared as an axiom.
-/

/-- Reduced factor of the three-segment green-start stand (independent of the red run length `b`). -/
def threeSegReducedFactor (a c : Nat) : Nat :=
  4 ^ (a + c + 1) - 3 ^ c * (2 * 4 ^ a + 3 ^ a)

/-- Ellison's published 1971 bound: for doubling counts above 27, a power of three below
`2 ^ m` leaves a gap whose fourth power is at least `2 ^ (3 * m)`. -/
def EllisonPowerGapBound : Prop :=
  ∀ m n : Nat, m > 27 → 3 ^ n < 2 ^ m → 2 ^ (3 * m) ≤ (2 ^ m - 3 ^ n) ^ 4

theorem three_pow_lt_four_pow (k : Nat) (hk : k ≥ 1) : 3 ^ k < 4 ^ k :=
  Nat.pow_lt_pow_left (by decide) (by omega)

/-- The subtracted part of the reduced factor is strictly smaller than `4 ^ (a + c + 1)`. -/
theorem threeSegReducedFactor_sub_lt (a c : Nat) (ha : a ≥ 1) (hc : c ≥ 1) :
    3 ^ c * (2 * 4 ^ a + 3 ^ a) < 4 ^ (a + c + 1) := by
  have h3a : 3 ^ a < 4 ^ a := three_pow_lt_four_pow a ha
  have h3c : 3 ^ (c + 1) < 4 ^ (c + 1) := three_pow_lt_four_pow (c + 1) (by omega)
  have h4a : 0 < 4 ^ a := Nat.pow_pos (by decide)
  have step1 : 3 ^ c * (2 * 4 ^ a + 3 ^ a) < 3 ^ c * (3 * 4 ^ a) := by
    apply Nat.mul_lt_mul_of_pos_left _ (Nat.pow_pos (by decide))
    omega
  have step2 : 3 ^ c * (3 * 4 ^ a) = 3 ^ (c + 1) * 4 ^ a := by
    rw [Nat.pow_succ]; ac_rfl
  have step3 : 3 ^ (c + 1) * 4 ^ a < 4 ^ (c + 1) * 4 ^ a :=
    Nat.mul_lt_mul_of_pos_right h3c h4a
  have step4 : 4 ^ (c + 1) * 4 ^ a = 4 ^ (a + c + 1) := by
    rw [← Nat.pow_add]; congr 1; omega
  omega

theorem threeSegReducedFactor_pos (a c : Nat) (ha : a ≥ 1) (hc : c ≥ 1) :
    0 < threeSegReducedFactor a c := by
  have := threeSegReducedFactor_sub_lt a c ha hc
  unfold threeSegReducedFactor
  omega

theorem threeSegReducedFactor_lt (a c : Nat) (ha : a ≥ 1) (hc : c ≥ 1) :
    threeSegReducedFactor a c < 2 ^ (2 * a + 2 * c + 2) := by
  have hlt := threeSegReducedFactor_sub_lt a c ha hc
  have hsub : 3 ^ c * (2 * 4 ^ a + 3 ^ a) ≥ 1 := by
    have h1 : 0 < 3 ^ c := Nat.pow_pos (by decide)
    have h2 : 0 < 4 ^ a := Nat.pow_pos (by decide)
    have h3 : 0 < 2 * 4 ^ a + 3 ^ a := Nat.add_pos_left (Nat.mul_pos (by decide) h2) _
    exact Nat.mul_pos h1 h3
  have hpow : 4 ^ (a + c + 1) = 2 ^ (2 * a + 2 * c + 2) := by
    rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul]
    congr 1
    omega
  unfold threeSegReducedFactor
  omega

theorem four_pow_eq_two_pow (k : Nat) : 4 ^ k = 2 ^ (2 * k) := by
  rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul]

/-- Subtraction-free form of the reduced divisibility identity:
`slope * 3^a + 2^(2a-1) * Pos + 3^(a+b) * (subtracted part of reduced factor)
  = 2^(2a-1) * Neg + 2^(2a-1) * slope + 3^(a+b) * 4^(a+c+1)`. -/
theorem threeSeg_reduced_additive_identity (a b c : Nat) (ha : a ≥ 1)
    (hOut : 2 ^ (2 * a + b + 2 * c + 2) > 3 ^ (a + b + c)) :
    threeSegSlope a b c * 3 ^ a
        + 2 ^ (2 * a - 1) * threeSegConstPos a b c
        + 3 ^ (a + b) * (3 ^ c * (2 * 4 ^ a + 3 ^ a))
      = 2 ^ (2 * a - 1) * threeSegConstNeg a b c
        + 2 ^ (2 * a - 1) * threeSegSlope a b c
        + 3 ^ (a + b) * 4 ^ (a + c + 1) := by
  have hSlope : threeSegSlope a b c + 3 ^ (a + b + c) = 2 ^ (2 * a + b + 2 * c + 2) := by
    unfold threeSegSlope; omega
  have eHalf : 2 * 2 ^ (2 * a - 1) = 4 ^ a := by
    rw [four_pow_eq_two_pow, ← Nat.pow_succ']
    congr 1
    omega
  have eM : 2 ^ (2 * a + b + 2 * c + 2) = 4 * (4 ^ a * 2 ^ b * 4 ^ c) := by
    have h4 : (4 : Nat) * 2 ^ (2 * a + b + 2 * c) = 2 ^ (2 * a + b + 2 * c + 2) := by
      rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add]
      congr 1
      omega
    rw [← h4, four_pow_eq_two_pow, four_pow_eq_two_pow, ← Nat.pow_add, ← Nat.pow_add]
  have eC3 : 2 ^ (2 * c + 3) = 8 * 4 ^ c := by
    rw [four_pow_eq_two_pow, show 2 * c + 3 = 3 + 2 * c by omega, Nat.pow_add]
  have eB3 : 2 ^ (b + 2 * c + 3) = 8 * (2 ^ b * 4 ^ c) := by
    rw [four_pow_eq_two_pow, show b + 2 * c + 3 = 3 + (b + 2 * c) by omega, Nat.pow_add,
      Nat.pow_add]
  have eTop : 4 ^ (a + c + 1) = 4 * (4 ^ a * 4 ^ c) := by
    rw [Nat.pow_succ, Nat.pow_add]
    ac_rfl
  have eAB : 3 ^ (a + b) = 3 ^ a * 3 ^ b := Nat.pow_add 3 a b
  have eABC : 3 ^ (a + b + c) = 3 ^ a * 3 ^ b * 3 ^ c := by
    rw [Nat.pow_add, Nat.pow_add]
  unfold threeSegConstPos threeSegConstNeg
  rw [eM] at hSlope
  rw [eC3, eB3, eTop, eAB, eABC, eM]
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  -- double both sides: 2 * 2^(2a-1) = 4^a
  have lhs :
      2 * (threeSegSlope a b c * 3 ^ a
        + 2 ^ (2 * a - 1) * (4 * (4 ^ a * 2 ^ b * 4 ^ c) + 8 * 4 ^ c * (3 ^ a * 3 ^ b))
        + 3 ^ a * 3 ^ b * (3 ^ c * (2 * 4 ^ a + 3 ^ a)))
      = 2 * (threeSegSlope a b c * 3 ^ a)
        + 4 ^ a * (4 * (4 ^ a * 2 ^ b * 4 ^ c) + 8 * 4 ^ c * (3 ^ a * 3 ^ b))
        + 2 * (3 ^ a * 3 ^ b * (3 ^ c * (2 * 4 ^ a + 3 ^ a))) := by
    simp only [Nat.mul_add, ← Nat.mul_assoc, eHalf]
  have rhs :
      2 * (2 ^ (2 * a - 1) * (8 * (2 ^ b * 4 ^ c) * 3 ^ a + 5 * (3 ^ a * 3 ^ b * 3 ^ c))
        + 2 ^ (2 * a - 1) * threeSegSlope a b c
        + 3 ^ a * 3 ^ b * (4 * (4 ^ a * 4 ^ c)))
      = 4 ^ a * (8 * (2 ^ b * 4 ^ c) * 3 ^ a + 5 * (3 ^ a * 3 ^ b * 3 ^ c))
        + 4 ^ a * threeSegSlope a b c
        + 2 * (3 ^ a * 3 ^ b * (4 * (4 ^ a * 4 ^ c))) := by
    simp only [Nat.mul_add, ← Nat.mul_assoc, eHalf]
  rw [lhs, rhs]
  simp only [Nat.mul_add]
  -- canonical monomials
  have c1 : 4 ^ a * (4 * (4 ^ a * 2 ^ b * 4 ^ c)) = 4 * (4 ^ a * 4 ^ a * 2 ^ b * 4 ^ c) := by ac_rfl
  have c2 : 4 ^ a * (8 * 4 ^ c * (3 ^ a * 3 ^ b)) = 8 * (4 ^ a * 4 ^ c * 3 ^ a * 3 ^ b) := by ac_rfl
  have c3 : 2 * (3 ^ a * 3 ^ b * (3 ^ c * (2 * 4 ^ a))) = 4 * (4 ^ a * 3 ^ a * 3 ^ b * 3 ^ c) := by
    rw [show 3 ^ a * 3 ^ b * (3 ^ c * (2 * 4 ^ a)) = 2 * (4 ^ a * 3 ^ a * 3 ^ b * 3 ^ c) by ac_rfl]
    omega
  have c4 : 2 * (3 ^ a * 3 ^ b * (3 ^ c * 3 ^ a)) = 2 * (3 ^ a * 3 ^ a * 3 ^ b * 3 ^ c) := by ac_rfl
  have c5 : 4 ^ a * (8 * (2 ^ b * 4 ^ c) * 3 ^ a) = 8 * (4 ^ a * 2 ^ b * 4 ^ c * 3 ^ a) := by ac_rfl
  have c6 : 4 ^ a * (5 * (3 ^ a * 3 ^ b * 3 ^ c)) = 5 * (4 ^ a * 3 ^ a * 3 ^ b * 3 ^ c) := by ac_rfl
  have c7 : 4 ^ a * threeSegSlope a b c = threeSegSlope a b c * 4 ^ a := Nat.mul_comm _ _
  have c8 : 2 * (3 ^ a * 3 ^ b * (4 * (4 ^ a * 4 ^ c))) = 8 * (4 ^ a * 4 ^ c * 3 ^ a * 3 ^ b) := by
    rw [show 3 ^ a * 3 ^ b * (4 * (4 ^ a * 4 ^ c)) = 4 * (4 ^ a * 4 ^ c * 3 ^ a * 3 ^ b) by ac_rfl]
    omega
  rw [c1, c2, c3, c4, c5, c6, c7, c8]
  -- slope relations
  have hs : threeSegSlope a b c * 4 ^ a + 4 ^ a * 3 ^ a * 3 ^ b * 3 ^ c
      = 4 * (4 ^ a * 4 ^ a * 2 ^ b * 4 ^ c) := by
    have := congrArg (fun t => t * 4 ^ a) hSlope
    rw [eABC] at this
    simp only [Nat.add_mul] at this
    rw [show 3 ^ a * 3 ^ b * 3 ^ c * 4 ^ a = 4 ^ a * 3 ^ a * 3 ^ b * 3 ^ c by ac_rfl,
      show 4 * (4 ^ a * 2 ^ b * 4 ^ c) * 4 ^ a = 4 * (4 ^ a * 4 ^ a * 2 ^ b * 4 ^ c) by ac_rfl] at this
    exact this
  have hlin : 2 * (threeSegSlope a b c * 3 ^ a) + 2 * (3 ^ a * 3 ^ a * 3 ^ b * 3 ^ c)
      = 8 * (4 ^ a * 2 ^ b * 4 ^ c * 3 ^ a) := by
    have := congrArg (fun t => 2 * 3 ^ a * t) hSlope
    rw [eABC] at this
    simp only [Nat.mul_add] at this
    rw [show 2 * 3 ^ a * threeSegSlope a b c = 2 * (threeSegSlope a b c * 3 ^ a) by ac_rfl,
      show 2 * 3 ^ a * (3 ^ a * 3 ^ b * 3 ^ c) = 2 * (3 ^ a * 3 ^ a * 3 ^ b * 3 ^ c) by ac_rfl,
      show 2 * 3 ^ a * (4 * (4 ^ a * 2 ^ b * 4 ^ c)) = 2 * 4 * (4 ^ a * 2 ^ b * 4 ^ c * 3 ^ a) by ac_rfl] at this
    omega
  omega


/-- **Divisibility identity:** if a positive Starting Seed sits on the Balance Point of an
outgrowing three-segment green-start stand, then
`slope * (3^a + 2^(2a-1) * (seed - 1)) = 3^(a+b) * reduced factor`. -/
theorem threeSeg_divisibility_identity (a b c seed : Nat) (ha : a ≥ 1) (hc : c ≥ 1)
    (hSeed : seed ≥ 1)
    (hOut : 2 ^ (2 * a + b + 2 * c + 2) > 3 ^ (a + b + c))
    (hBal : threeSegSlope a b c * seed + threeSegConstNeg a b c = threeSegConstPos a b c) :
    threeSegSlope a b c * (3 ^ a + 2 ^ (2 * a - 1) * (seed - 1))
      = 3 ^ (a + b) * threeSegReducedFactor a c := by
  have hAdd := threeSeg_reduced_additive_identity a b c ha hOut
  have hSub := threeSegReducedFactor_sub_lt a c ha hc
  have hR : threeSegReducedFactor a c + 3 ^ c * (2 * 4 ^ a + 3 ^ a) = 4 ^ (a + c + 1) := by
    unfold threeSegReducedFactor
    omega
  have hSeedSplit : threeSegSlope a b c * seed
      = threeSegSlope a b c * (seed - 1) + threeSegSlope a b c := by
    conv => lhs; rw [show seed = (seed - 1) + 1 by omega]
    rw [Nat.mul_add, Nat.mul_one]
  have hPos : 2 ^ (2 * a - 1) * threeSegConstPos a b c
      = 2 ^ (2 * a - 1) * (threeSegSlope a b c * (seed - 1))
        + 2 ^ (2 * a - 1) * threeSegSlope a b c
        + 2 ^ (2 * a - 1) * threeSegConstNeg a b c := by
    rw [← hBal, hSeedSplit]
    simp only [Nat.mul_add]
  rw [hPos] at hAdd
  have hTop : 3 ^ (a + b) * 4 ^ (a + c + 1)
      = 3 ^ (a + b) * threeSegReducedFactor a c
        + 3 ^ (a + b) * (3 ^ c * (2 * 4 ^ a + 3 ^ a)) := by
    rw [← hR, Nat.mul_add]
  rw [hTop] at hAdd
  rw [Nat.mul_add]
  have hcomm : 2 ^ (2 * a - 1) * (threeSegSlope a b c * (seed - 1))
      = threeSegSlope a b c * (2 ^ (2 * a - 1) * (seed - 1)) := by ac_rfl
  rw [hcomm] at hAdd
  omega

theorem three_not_dvd_two_pow (m : Nat) : ¬ 3 ∣ 2 ^ m := by
  induction m with
  | zero => decide
  | succ m ih =>
    intro h
    obtain ⟨k, hk⟩ := h
    rw [Nat.pow_succ] at hk
    apply ih
    -- 2^m mod 3 is never 0: from 2 * 2^m = 3 * k, parity and mod 3
    refine ⟨2 * k - 2 ^ m, ?_⟩
    omega

/-- The slope `2^m - 3^n` is coprime to `3^(a+b)`: three does not divide a power of two. -/
theorem threeSeg_slope_coprime_three_pow (a b c : Nat) (ha : a ≥ 1) (hb : b ≥ 1) (hc : c ≥ 1)
    (hOut : 2 ^ (2 * a + b + 2 * c + 2) > 3 ^ (a + b + c)) :
    Nat.Coprime (threeSegSlope a b c) (3 ^ (a + b)) := by
  have hNot : ¬ 3 ∣ threeSegSlope a b c := by
    intro hDvd
    have hPow : 3 ∣ 3 ^ (a + b + c) :=
      ⟨3 ^ (a + b + c - 1), by rw [← Nat.pow_succ']; congr 1; omega⟩
    have hSum : 3 ∣ threeSegSlope a b c + 3 ^ (a + b + c) := Nat.dvd_add hDvd hPow
    have hEq : threeSegSlope a b c + 3 ^ (a + b + c) = 2 ^ (2 * a + b + 2 * c + 2) := by
      unfold threeSegSlope; omega
    rw [hEq] at hSum
    exact three_not_dvd_two_pow _ hSum
  have hgcd : Nat.gcd 3 (threeSegSlope a b c) = 1 := by
    have hdvd : Nat.gcd 3 (threeSegSlope a b c) ∣ 3 := Nat.gcd_dvd_left _ _
    have hle : Nat.gcd 3 (threeSegSlope a b c) ≤ 3 := Nat.le_of_dvd (by decide) hdvd
    have hpos : 0 < Nat.gcd 3 (threeSegSlope a b c) := Nat.gcd_pos_of_pos_left _ (by decide)
    rcases (by omega : Nat.gcd 3 (threeSegSlope a b c) = 1 ∨ Nat.gcd 3 (threeSegSlope a b c) = 2 ∨
        Nat.gcd 3 (threeSegSlope a b c) = 3) with h | h | h
    · exact h
    · exfalso
      have h2 : 2 ∣ 3 := h ▸ hdvd
      omega
    · exact absurd (h ▸ Nat.gcd_dvd_right 3 (threeSegSlope a b c)) hNot
  have hcop : Nat.Coprime 3 (threeSegSlope a b c) := hgcd
  exact (Nat.Coprime.pow_left (a + b) hcop).symm

/-- **Balance Point forces a small slope:** if a positive Starting Seed sits on the Balance Point
of an outgrowing three-segment green-start stand with `a, b, c ≥ 1`, then
`0 < slope < 2^(2a+2c+2)`. -/
theorem threeSeg_balance_forces_gap_lt (a b c seed : Nat)
    (ha : a ≥ 1) (hb : b ≥ 1) (hc : c ≥ 1) (hSeed : seed ≥ 1)
    (hOut : 2 ^ (2 * a + b + 2 * c + 2) > 3 ^ (a + b + c))
    (hBal : threeSegSlope a b c * seed + threeSegConstNeg a b c = threeSegConstPos a b c) :
    0 < 2 ^ (2 * a + b + 2 * c + 2) - 3 ^ (a + b + c) ∧
    2 ^ (2 * a + b + 2 * c + 2) - 3 ^ (a + b + c) < 2 ^ (2 * a + 2 * c + 2) := by
  have hId := threeSeg_divisibility_identity a b c seed ha hc hSeed hOut hBal
  have hCop := threeSeg_slope_coprime_three_pow a b c ha hb hc hOut
  have hDvdProd : threeSegSlope a b c ∣ 3 ^ (a + b) * threeSegReducedFactor a c :=
    ⟨_, hId.symm⟩
  have hDvd : threeSegSlope a b c ∣ threeSegReducedFactor a c :=
    Nat.Coprime.dvd_of_dvd_mul_left hCop hDvdProd
  have hRpos := threeSegReducedFactor_pos a c ha hc
  have hRlt := threeSegReducedFactor_lt a c ha hc
  have hLe : threeSegSlope a b c ≤ threeSegReducedFactor a c := Nat.le_of_dvd hRpos hDvd
  simp only [threeSegSlope] at hLe ⊢
  constructor
  · omega
  · omega



/-- If `x < y` and `k ≥ 1`, then `x ^ k < y ^ k`. -/
theorem pow_lt_pow_of_lt {x y : Nat} (h : x < y) {k : Nat} (hk : k ≥ 1) : x ^ k < y ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact Nat.pow_lt_pow_left h (by omega)

/-- **Small slope forces a large doubling count and a fourth-power gap bound.**
If `a, b, c ≥ 1`, the stand is outgrowing, and `slope < 2^(2a+2c+2)`, then with
`m = 2a+b+2c+2` and `n = a+b+c`: `m ≥ 10` and `(2^m - 3^n)^4 < 2^(3m)`. -/
theorem threeSeg_gap_forces_m_ge_ten_and_fourth_power (a b c : Nat)
    (ha : a ≥ 1) (hb : b ≥ 1) (hc : c ≥ 1)
    (hOut : 2 ^ (2 * a + b + 2 * c + 2) > 3 ^ (a + b + c))
    (hGap : 2 ^ (2 * a + b + 2 * c + 2) - 3 ^ (a + b + c) < 2 ^ (2 * a + 2 * c + 2)) :
    2 * a + b + 2 * c + 2 ≥ 10 ∧
    (2 ^ (2 * a + b + 2 * c + 2) - 3 ^ (a + b + c)) ^ 4 < 2 ^ (3 * (2 * a + b + 2 * c + 2)) := by
  -- 2^(m-1) < 3^n
  have hsplit : 2 ^ (2 * a + b + 2 * c + 2) = 2 * 2 ^ (2 * a + b + 2 * c + 1) := by
    rw [show 2 * a + b + 2 * c + 2 = (2 * a + b + 2 * c + 1) + 1 by omega, Nat.pow_succ]
    omega
  have hhalf : 2 ^ (2 * a + 2 * c + 2) ≤ 2 ^ (2 * a + b + 2 * c + 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hlow : 2 ^ (2 * a + b + 2 * c + 1) < 3 ^ (a + b + c) := by omega
  -- 2^(5(m-1)) < 3^(5n) < 2^(8n)
  have h5 : (2 ^ (2 * a + b + 2 * c + 1)) ^ 5 < (3 ^ (a + b + c)) ^ 5 :=
    pow_lt_pow_of_lt hlow (by decide)
  have h8 : (3 ^ (a + b + c)) ^ 5 < (2 ^ (8 * (a + b + c))) := by
    have h35 : (3 : Nat) ^ 5 < 2 ^ 8 := by decide
    have := pow_lt_pow_of_lt h35 (k := a + b + c) (by omega)
    rw [Nat.pow_right_comm 3 (a + b + c) 5, Nat.pow_mul 2 8 (a + b + c)]
    exact this
  have hchain : 2 ^ (5 * (2 * a + b + 2 * c + 1)) < 2 ^ (8 * (a + b + c)) := by
    have e3 : (2 ^ (2 * a + b + 2 * c + 1)) ^ 5 = 2 ^ (5 * (2 * a + b + 2 * c + 1)) := by
      rw [← Nat.pow_mul, Nat.mul_comm]
    rw [← e3]
    exact Nat.lt_trans h5 h8
  have hexp : 5 * (2 * a + b + 2 * c + 1) < 8 * (a + b + c) :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hchain
  -- m ≥ 10
  have hm10 : 2 * a + b + 2 * c + 2 ≥ 10 := by omega
  -- 4 * (2a+2c+2) < 3m
  have h43 : 4 * (2 * a + 2 * c + 2) < 3 * (2 * a + b + 2 * c + 2) := by omega
  -- fourth power
  have hDlt : 2 ^ (2 * a + b + 2 * c + 2) - 3 ^ (a + b + c) < 2 ^ (2 * a + 2 * c + 2) := hGap
  have hDpos : 0 < 2 ^ (2 * a + b + 2 * c + 2) - 3 ^ (a + b + c) := by omega
  have hpow4 : (2 ^ (2 * a + b + 2 * c + 2) - 3 ^ (a + b + c)) ^ 4 < (2 ^ (2 * a + 2 * c + 2)) ^ 4 :=
    pow_lt_pow_of_lt hDlt (by decide)
  have hpowEq : (2 ^ (2 * a + 2 * c + 2)) ^ 4 = 2 ^ (4 * (2 * a + 2 * c + 2)) := by
    rw [← Nat.pow_mul, Nat.mul_comm]
  have hle : 2 ^ (4 * (2 * a + 2 * c + 2)) ≤ 2 ^ (3 * (2 * a + b + 2 * c + 2) - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hlast : 2 ^ (3 * (2 * a + b + 2 * c + 2) - 1) < 2 ^ (3 * (2 * a + b + 2 * c + 2)) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  refine ⟨hm10, ?_⟩
  omega

/-- **Small doubling-count closure:** for `10 ≤ m ≤ 27` and `3^n < 2^m`,
`2^(3m) ≤ (2^m - 3^n)^4`. For each `m`, the smallest gap occurs at the largest such `n`. -/
theorem threeSeg_no_small_gap_10_to_27 (m n : Nat) (hm : 10 ≤ m) (hm' : m ≤ 27)
    (h : 3 ^ n < 2 ^ m) :
    2 ^ (3 * m) ≤ (2 ^ m - 3 ^ n) ^ 4 := by
  rcases (show m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 ∨ m = 16 ∨ m = 17 ∨ m = 18 ∨ m = 19 ∨ m = 20 ∨ m = 21 ∨ m = 22 ∨ m = 23 ∨ m = 24 ∨ m = 25 ∨ m = 26 ∨ m = 27 by omega) with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  case _ =>
    have hn : n ≤ 6 := by
      by_cases hle : n ≤ 6
      · exact hle
      · exfalso
        have hge : 3 ^ 7 ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
        have c1 : 3 ^ 7 = 2187 := by decide
        have c2 : (2 : Nat) ^ 10 = 1024 := by decide
        omega
    have hmono : 3 ^ n ≤ 3 ^ 6 := Nat.pow_le_pow_right (by decide) hn
    have hgap : 1024 - 729 ≤ 2 ^ 10 - 3 ^ n := by
      have c1 : 3 ^ 6 = 729 := by decide
      have c2 : (2 : Nat) ^ 10 = 1024 := by decide
      omega
    have hpow := Nat.pow_le_pow_left hgap 4
    have c3 : (1024 - 729) ^ 4 = 7573350625 := by decide
    have c4 : (2 : Nat) ^ (3 * 10) = 1073741824 := by decide
    omega
  case _ =>
    have hn : n ≤ 6 := by
      by_cases hle : n ≤ 6
      · exact hle
      · exfalso
        have hge : 3 ^ 7 ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
        have c1 : 3 ^ 7 = 2187 := by decide
        have c2 : (2 : Nat) ^ 11 = 2048 := by decide
        omega
    have hmono : 3 ^ n ≤ 3 ^ 6 := Nat.pow_le_pow_right (by decide) hn
    have hgap : 2048 - 729 ≤ 2 ^ 11 - 3 ^ n := by
      have c1 : 3 ^ 6 = 729 := by decide
      have c2 : (2 : Nat) ^ 11 = 2048 := by decide
      omega
    have hpow := Nat.pow_le_pow_left hgap 4
    have c3 : (2048 - 729) ^ 4 = 3026768337121 := by decide
    have c4 : (2 : Nat) ^ (3 * 11) = 8589934592 := by decide
    omega
  case _ =>
    have hn : n ≤ 7 := by
      by_cases hle : n ≤ 7
      · exact hle
      · exfalso
        have hge : 3 ^ 8 ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
        have c1 : 3 ^ 8 = 6561 := by decide
        have c2 : (2 : Nat) ^ 12 = 4096 := by decide
        omega
    have hmono : 3 ^ n ≤ 3 ^ 7 := Nat.pow_le_pow_right (by decide) hn
    have hgap : 4096 - 2187 ≤ 2 ^ 12 - 3 ^ n := by
      have c1 : 3 ^ 7 = 2187 := by decide
      have c2 : (2 : Nat) ^ 12 = 4096 := by decide
      omega
    have hpow := Nat.pow_le_pow_left hgap 4
    have c3 : (4096 - 2187) ^ 4 = 13280784006961 := by decide
    have c4 : (2 : Nat) ^ (3 * 12) = 68719476736 := by decide
    omega
  case _ =>
    have hn : n ≤ 8 := by
      by_cases hle : n ≤ 8
      · exact hle
      · exfalso
        have hge : 3 ^ 9 ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
        have c1 : 3 ^ 9 = 19683 := by decide
        have c2 : (2 : Nat) ^ 13 = 8192 := by decide
        omega
    have hmono : 3 ^ n ≤ 3 ^ 8 := Nat.pow_le_pow_right (by decide) hn
    have hgap : 8192 - 6561 ≤ 2 ^ 13 - 3 ^ n := by
      have c1 : 3 ^ 8 = 6561 := by decide
      have c2 : (2 : Nat) ^ 13 = 8192 := by decide
      omega
    have hpow := Nat.pow_le_pow_left hgap 4
    have c3 : (8192 - 6561) ^ 4 = 7076456545921 := by decide
    have c4 : (2 : Nat) ^ (3 * 13) = 549755813888 := by decide
    omega
  case _ =>
    have hn : n ≤ 8 := by
      by_cases hle : n ≤ 8
      · exact hle
      · exfalso
        have hge : 3 ^ 9 ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
        have c1 : 3 ^ 9 = 19683 := by decide
        have c2 : (2 : Nat) ^ 14 = 16384 := by decide
        omega
    have hmono : 3 ^ n ≤ 3 ^ 8 := Nat.pow_le_pow_right (by decide) hn
    have hgap : 16384 - 6561 ≤ 2 ^ 14 - 3 ^ n := by
      have c1 : 3 ^ 8 = 6561 := by decide
      have c2 : (2 : Nat) ^ 14 = 16384 := by decide
      omega
    have hpow := Nat.pow_le_pow_left hgap 4
    have c3 : (16384 - 6561) ^ 4 = 9310576572186241 := by decide
    have c4 : (2 : Nat) ^ (3 * 14) = 4398046511104 := by decide
    omega
  case _ =>
    have hn : n ≤ 9 := by
      by_cases hle : n ≤ 9
      · exact hle
      · exfalso
        have hge : 3 ^ 10 ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
        have c1 : 3 ^ 10 = 59049 := by decide
        have c2 : (2 : Nat) ^ 15 = 32768 := by decide
        omega
    have hmono : 3 ^ n ≤ 3 ^ 9 := Nat.pow_le_pow_right (by decide) hn
    have hgap : 32768 - 19683 ≤ 2 ^ 15 - 3 ^ n := by
      have c1 : 3 ^ 9 = 19683 := by decide
      have c2 : (2 : Nat) ^ 15 = 32768 := by decide
      omega
    have hpow := Nat.pow_le_pow_left hgap 4
    have c3 : (32768 - 19683) ^ 4 = 29315338136700625 := by decide
    have c4 : (2 : Nat) ^ (3 * 15) = 35184372088832 := by decide
    omega
  case _ =>
    have hn : n ≤ 10 := by
      by_cases hle : n ≤ 10
      · exact hle
      · exfalso
        have hge : 3 ^ 11 ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
        have c1 : 3 ^ 11 = 177147 := by decide
        have c2 : (2 : Nat) ^ 16 = 65536 := by decide
        omega
    have hmono : 3 ^ n ≤ 3 ^ 10 := Nat.pow_le_pow_right (by decide) hn
    have hgap : 65536 - 59049 ≤ 2 ^ 16 - 3 ^ n := by
      have c1 : 3 ^ 10 = 59049 := by decide
      have c2 : (2 : Nat) ^ 16 = 65536 := by decide
      omega
    have hpow := Nat.pow_le_pow_left hgap 4
    have c3 : (65536 - 59049) ^ 4 = 1770824784406561 := by decide
    have c4 : (2 : Nat) ^ (3 * 16) = 281474976710656 := by decide
    omega
  case _ =>
    have hn : n ≤ 10 := by
      by_cases hle : n ≤ 10
      · exact hle
      · exfalso
        have hge : 3 ^ 11 ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
        have c1 : 3 ^ 11 = 177147 := by decide
        have c2 : (2 : Nat) ^ 17 = 131072 := by decide
        omega
    have hmono : 3 ^ n ≤ 3 ^ 10 := Nat.pow_le_pow_right (by decide) hn
    have hgap : 131072 - 59049 ≤ 2 ^ 17 - 3 ^ n := by
      have c1 : 3 ^ 10 = 59049 := by decide
      have c2 : (2 : Nat) ^ 17 = 131072 := by decide
      omega
    have hpow := Nat.pow_le_pow_left hgap 4
    have c3 : (131072 - 59049) ^ 4 = 26908211273520375841 := by decide
    have c4 : (2 : Nat) ^ (3 * 17) = 2251799813685248 := by decide
    omega
  case _ =>
    have hn : n ≤ 11 := by
      by_cases hle : n ≤ 11
      · exact hle
      · exfalso
        have hge : 3 ^ 12 ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
        have c1 : 3 ^ 12 = 531441 := by decide
        have c2 : (2 : Nat) ^ 18 = 262144 := by decide
        omega
    have hmono : 3 ^ n ≤ 3 ^ 11 := Nat.pow_le_pow_right (by decide) hn
    have hgap : 262144 - 177147 ≤ 2 ^ 18 - 3 ^ n := by
      have c1 : 3 ^ 11 = 177147 := by decide
      have c2 : (2 : Nat) ^ 18 = 262144 := by decide
      omega
    have hpow := Nat.pow_le_pow_left hgap 4
    have c3 : (262144 - 177147) ^ 4 = 52193255890140820081 := by decide
    have c4 : (2 : Nat) ^ (3 * 18) = 18014398509481984 := by decide
    omega
  case _ =>
    have hn : n ≤ 11 := by
      by_cases hle : n ≤ 11
      · exact hle
      · exfalso
        have hge : 3 ^ 12 ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
        have c1 : 3 ^ 12 = 531441 := by decide
        have c2 : (2 : Nat) ^ 19 = 524288 := by decide
        omega
    have hmono : 3 ^ n ≤ 3 ^ 11 := Nat.pow_le_pow_right (by decide) hn
    have hgap : 524288 - 177147 ≤ 2 ^ 19 - 3 ^ n := by
      have c1 : 3 ^ 11 = 177147 := by decide
      have c2 : (2 : Nat) ^ 19 = 524288 := by decide
      omega
    have hpow := Nat.pow_le_pow_left hgap 4
    have c3 : (524288 - 177147) ^ 4 = 14521906652571240002161 := by decide
    have c4 : (2 : Nat) ^ (3 * 19) = 144115188075855872 := by decide
    omega
  case _ =>
    have hn : n ≤ 12 := by
      by_cases hle : n ≤ 12
      · exact hle
      · exfalso
        have hge : 3 ^ 13 ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
        have c1 : 3 ^ 13 = 1594323 := by decide
        have c2 : (2 : Nat) ^ 20 = 1048576 := by decide
        omega
    have hmono : 3 ^ n ≤ 3 ^ 12 := Nat.pow_le_pow_right (by decide) hn
    have hgap : 1048576 - 531441 ≤ 2 ^ 20 - 3 ^ n := by
      have c1 : 3 ^ 12 = 531441 := by decide
      have c2 : (2 : Nat) ^ 20 = 1048576 := by decide
      omega
    have hpow := Nat.pow_le_pow_left hgap 4
    have c3 : (1048576 - 531441) ^ 4 = 71518060497160537650625 := by decide
    have c4 : (2 : Nat) ^ (3 * 20) = 1152921504606846976 := by decide
    omega
  case _ =>
    have hn : n ≤ 13 := by
      by_cases hle : n ≤ 13
      · exact hle
      · exfalso
        have hge : 3 ^ 14 ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
        have c1 : 3 ^ 14 = 4782969 := by decide
        have c2 : (2 : Nat) ^ 21 = 2097152 := by decide
        omega
    have hmono : 3 ^ n ≤ 3 ^ 13 := Nat.pow_le_pow_right (by decide) hn
    have hgap : 2097152 - 1594323 ≤ 2 ^ 21 - 3 ^ n := by
      have c1 : 3 ^ 13 = 1594323 := by decide
      have c2 : (2 : Nat) ^ 21 = 2097152 := by decide
      omega
    have hpow := Nat.pow_le_pow_left hgap 4
    have c3 : (2097152 - 1594323) ^ 4 = 63926550207889444504081 := by decide
    have c4 : (2 : Nat) ^ (3 * 21) = 9223372036854775808 := by decide
    omega
  case _ =>
    have hn : n ≤ 13 := by
      by_cases hle : n ≤ 13
      · exact hle
      · exfalso
        have hge : 3 ^ 14 ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
        have c1 : 3 ^ 14 = 4782969 := by decide
        have c2 : (2 : Nat) ^ 22 = 4194304 := by decide
        omega
    have hmono : 3 ^ n ≤ 3 ^ 13 := Nat.pow_le_pow_right (by decide) hn
    have hgap : 4194304 - 1594323 ≤ 2 ^ 22 - 3 ^ n := by
      have c1 : 3 ^ 13 = 1594323 := by decide
      have c2 : (2 : Nat) ^ 22 = 4194304 := by decide
      omega
    have hpow := Nat.pow_le_pow_left hgap 4
    have c3 : (4194304 - 1594323) ^ 4 = 45696264238642088666530321 := by decide
    have c4 : (2 : Nat) ^ (3 * 22) = 73786976294838206464 := by decide
    omega
  case _ =>
    have hn : n ≤ 14 := by
      by_cases hle : n ≤ 14
      · exact hle
      · exfalso
        have hge : 3 ^ 15 ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
        have c1 : 3 ^ 15 = 14348907 := by decide
        have c2 : (2 : Nat) ^ 23 = 8388608 := by decide
        omega
    have hmono : 3 ^ n ≤ 3 ^ 14 := Nat.pow_le_pow_right (by decide) hn
    have hgap : 8388608 - 4782969 ≤ 2 ^ 23 - 3 ^ n := by
      have c1 : 3 ^ 14 = 4782969 := by decide
      have c2 : (2 : Nat) ^ 23 = 8388608 := by decide
      omega
    have hpow := Nat.pow_le_pow_left hgap 4
    have c3 : (8388608 - 4782969) ^ 4 = 169016447956526635732019041 := by decide
    have c4 : (2 : Nat) ^ (3 * 23) = 590295810358705651712 := by decide
    omega
  case _ =>
    have hn : n ≤ 15 := by
      by_cases hle : n ≤ 15
      · exact hle
      · exfalso
        have hge : 3 ^ 16 ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
        have c1 : 3 ^ 16 = 43046721 := by decide
        have c2 : (2 : Nat) ^ 24 = 16777216 := by decide
        omega
    have hmono : 3 ^ n ≤ 3 ^ 15 := Nat.pow_le_pow_right (by decide) hn
    have hgap : 16777216 - 14348907 ≤ 2 ^ 24 - 3 ^ n := by
      have c1 : 3 ^ 15 = 14348907 := by decide
      have c2 : (2 : Nat) ^ 24 = 16777216 := by decide
      omega
    have hpow := Nat.pow_le_pow_left hgap 4
    have c3 : (16777216 - 14348907) ^ 4 = 34770889265756401385469361 := by decide
    have c4 : (2 : Nat) ^ (3 * 24) = 4722366482869645213696 := by decide
    omega
  case _ =>
    have hn : n ≤ 15 := by
      by_cases hle : n ≤ 15
      · exact hle
      · exfalso
        have hge : 3 ^ 16 ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
        have c1 : 3 ^ 16 = 43046721 := by decide
        have c2 : (2 : Nat) ^ 25 = 33554432 := by decide
        omega
    have hmono : 3 ^ n ≤ 3 ^ 15 := Nat.pow_le_pow_right (by decide) hn
    have hgap : 33554432 - 14348907 ≤ 2 ^ 25 - 3 ^ n := by
      have c1 : 3 ^ 15 = 14348907 := by decide
      have c2 : (2 : Nat) ^ 25 = 33554432 := by decide
      omega
    have hpow := Nat.pow_le_pow_left hgap 4
    have c3 : (33554432 - 14348907) ^ 4 = 136051938455551965013781640625 := by decide
    have c4 : (2 : Nat) ^ (3 * 25) = 37778931862957161709568 := by decide
    omega
  case _ =>
    have hn : n ≤ 16 := by
      by_cases hle : n ≤ 16
      · exact hle
      · exfalso
        have hge : 3 ^ 17 ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
        have c1 : 3 ^ 17 = 129140163 := by decide
        have c2 : (2 : Nat) ^ 26 = 67108864 := by decide
        omega
    have hmono : 3 ^ n ≤ 3 ^ 16 := Nat.pow_le_pow_right (by decide) hn
    have hgap : 67108864 - 43046721 ≤ 2 ^ 26 - 3 ^ n := by
      have c1 : 3 ^ 16 = 43046721 := by decide
      have c2 : (2 : Nat) ^ 26 = 67108864 := by decide
      omega
    have hpow := Nat.pow_le_pow_left hgap 4
    have c3 : (67108864 - 43046721) ^ 4 = 335225628597541590045229497601 := by decide
    have c4 : (2 : Nat) ^ (3 * 26) = 302231454903657293676544 := by decide
    omega
  case _ =>
    have hn : n ≤ 17 := by
      by_cases hle : n ≤ 17
      · exact hle
      · exfalso
        have hge : 3 ^ 18 ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
        have c1 : 3 ^ 18 = 387420489 := by decide
        have c2 : (2 : Nat) ^ 27 = 134217728 := by decide
        omega
    have hmono : 3 ^ n ≤ 3 ^ 17 := Nat.pow_le_pow_right (by decide) hn
    have hgap : 134217728 - 129140163 ≤ 2 ^ 27 - 3 ^ n := by
      have c1 : 3 ^ 17 = 129140163 := by decide
      have c2 : (2 : Nat) ^ 27 = 134217728 := by decide
      omega
    have hpow := Nat.pow_le_pow_left hgap 4
    have c3 : (134217728 - 129140163) ^ 4 = 664694318711494086089100625 := by decide
    have c4 : (2 : Nat) ^ (3 * 27) = 2417851639229258349412352 := by decide
    omega


/-- A Starting Seed is a blue seed `5 mod 8`, hence at least 5. -/
theorem seed_ge_five_of_selfGrafting {word : LimbWord} {seed bearerIdx : Nat}
    (h : selfGrafting word seed bearerIdx) : seed ≥ 5 := by
  rcases h with ⟨hLimb, _⟩
  have hs : seed % 8 = 5 := hLimb.1
  omega

/-- **No positive Starting Seed sits on the Balance Point** of an outgrowing three-segment
green-start stand with `a, b, c ≥ 1`, assuming Ellison's power-gap bound. -/
theorem threeSeg_balance_never_positive_int_of_ellison (hEllison : EllisonPowerGapBound)
    (a b c seed : Nat) (ha : a ≥ 1) (hb : b ≥ 1) (hc : c ≥ 1) (hSeed : seed ≥ 1)
    (hOut : 3 ^ (a + b + c) < 2 ^ (2 * a + b + 2 * c + 2)) :
    threeSegSlope a b c * seed + threeSegConstNeg a b c ≠ threeSegConstPos a b c := by
  intro hBal
  have hGap := threeSeg_balance_forces_gap_lt a b c seed ha hb hc hSeed (by omega) hBal
  have hForce := threeSeg_gap_forces_m_ge_ten_and_fourth_power a b c ha hb hc (by omega) hGap.2
  by_cases hSmall : 2 * a + b + 2 * c + 2 ≤ 27
  · have hNo := threeSeg_no_small_gap_10_to_27 (2 * a + b + 2 * c + 2) (a + b + c)
      hForce.1 hSmall hOut
    omega
  · have hBig := hEllison (2 * a + b + 2 * c + 2) (a + b + c) (by omega) hOut
    omega

/-- **Master universal sealing theorem** (assuming Ellison's published 1971 bound):
every three-segment green-start vine-tip scion candidate `G_a R_b G_c` with `a, b, c ≥ 1`
is sealed, for every Starting Seed, whether the stand is shrinking or outgrowing. -/
theorem threeSeg_complete_stand_sealed_of_ellison (hEllison : EllisonPowerGapBound)
    (a b c seed : Nat) (ha : a ≥ 1) (hb : b ≥ 1) (hc : c ≥ 1) :
    ¬ selfGrafting (threeSegWord a b c) seed (a + b + c) := by
  by_cases hShrink : 2 ^ (2 * a + b + 2 * c + 2) ≤ 3 ^ (a + b + c)
  · exact threeSeg_shrinking_sealed a b c seed hShrink
  · have hOut : 2 ^ (2 * a + b + 2 * c + 2) > 3 ^ (a + b + c) := by omega
    intro hGraft
    have hSeed : seed ≥ 5 := seed_ge_five_of_selfGrafting hGraft
    apply threeSeg_sealed_of_createdSeed_ne a b c seed _ hGraft
    intro bearer hWalk hEq
    have hBal := (threeSeg_outgrowing_createdSeed_eq_iff a b c seed bearer hOut hWalk).mp hEq
    exact threeSeg_balance_never_positive_int_of_ellison hEllison a b c seed ha hb hc (by omega)
      (by omega) hBal


end LeanStructural
