import RedRunsByStart

/-!
# Blue Seeds and Track Roots: The Whorl Bijection `4 * bearer + 1`

Pure `Nat` formalization, in Goldie's botanical naming:
- **One-step bearer bijection**: `whorlStep bearer = 4 * bearer + 1` maps the odd numbers
  bijectively onto the blue seeds (`5 mod 8`), with inverse `bearerOfSeed seed = (seed - 1) / 4`.
- **Track-root finite-depth bijection**: every blue seed is reached from a unique track root
  (an odd number that is not a seed, i.e. a short shoot or a long shoot) by a unique finite
  number `depth ≥ 1` of whorl steps.
-/

namespace LeanStructural

/-! ## One-step bearer bijection -/

/-- Whorl step of a bearer: `4 * bearer + 1`. -/
def whorlStep (bearer : Nat) : Nat :=
  4 * bearer + 1

/-- Bearer of a blue seed: `(seed - 1) / 4`. -/
def bearerOfSeed (seed : Nat) : Nat :=
  (seed - 1) / 4

theorem whorlStep_eq_sprout (bearer : Nat) : whorlStep bearer = sprout bearer := rfl

/-- Every odd bearer produces a blue seed. -/
theorem whorlStep_isSeed_of_isOdd {bearer : Nat} (hOdd : isOdd bearer) :
    isSeed (whorlStep bearer) := by
  unfold isOdd at hOdd
  unfold isSeed whorlStep
  omega

/-- The bearer map inverts the whorl step. -/
theorem bearerOfSeed_whorlStep (bearer : Nat) :
    bearerOfSeed (whorlStep bearer) = bearer := by
  unfold bearerOfSeed whorlStep
  omega

/-- The bearer of a blue seed is odd. -/
theorem bearerOfSeed_isOdd_of_isSeed {seed : Nat} (hSeed : isSeed seed) :
    isOdd (bearerOfSeed seed) := by
  unfold isSeed at hSeed
  unfold isOdd bearerOfSeed
  omega

/-- The whorl step inverts the bearer map on blue seeds. -/
theorem whorlStep_bearerOfSeed {seed : Nat} (hSeed : isSeed seed) :
    whorlStep (bearerOfSeed seed) = seed := by
  unfold isSeed at hSeed
  unfold whorlStep bearerOfSeed
  omega

/-- A blue seed is the whorl step of an odd bearer exactly when that bearer is its bearer. -/
theorem whorlStep_eq_iff_of_isSeed {bearer seed : Nat} (hSeed : isSeed seed) :
    whorlStep bearer = seed ↔ bearer = bearerOfSeed seed := by
  constructor
  · intro hEq
    rw [← hEq, bearerOfSeed_whorlStep]
  · intro hEq
    rw [hEq, whorlStep_bearerOfSeed hSeed]

/-- Injectivity of the whorl step (zero overlaps). -/
theorem whorlStep_injective {bearer₁ bearer₂ : Nat}
    (hEq : whorlStep bearer₁ = whorlStep bearer₂) : bearer₁ = bearer₂ := by
  unfold whorlStep at hEq
  omega

/-- Surjectivity onto the blue seeds (zero gaps). -/
theorem whorlStep_surjective_onto_seeds {seed : Nat} (hSeed : isSeed seed) :
    ∃ bearer : Nat, isOdd bearer ∧ whorlStep bearer = seed :=
  ⟨bearerOfSeed seed, bearerOfSeed_isOdd_of_isSeed hSeed, whorlStep_bearerOfSeed hSeed⟩

/-- One-step bearer bijection: the odd bearers and the blue seeds are in bijection. -/
theorem whorlStep_bijection_odd_bearers_seeds :
    (∀ bearer : Nat, isOdd bearer → isSeed (whorlStep bearer)) ∧
    (∀ seed : Nat, isSeed seed → isOdd (bearerOfSeed seed)) ∧
    (∀ bearer : Nat, bearerOfSeed (whorlStep bearer) = bearer) ∧
    (∀ seed : Nat, isSeed seed → whorlStep (bearerOfSeed seed) = seed) ∧
    (∀ bearer₁ bearer₂ : Nat, whorlStep bearer₁ = whorlStep bearer₂ → bearer₁ = bearer₂) ∧
    (∀ seed : Nat, isSeed seed → ∃ bearer : Nat, isOdd bearer ∧ whorlStep bearer = seed) :=
  ⟨fun _ hOdd => whorlStep_isSeed_of_isOdd hOdd,
    fun _ hSeed => bearerOfSeed_isOdd_of_isSeed hSeed,
    bearerOfSeed_whorlStep,
    fun _ hSeed => whorlStep_bearerOfSeed hSeed,
    fun _ _ hEq => whorlStep_injective hEq,
    fun _ hSeed => whorlStep_surjective_onto_seeds hSeed⟩

/-! ## Track-root finite-depth bijection -/

/-- Repeated whorl steps from a track root: `0` steps give the track root,
each further step applies `4 * _ + 1`. -/
def whorlIterate (trackRoot : Nat) : Nat → Nat
  | 0 => trackRoot
  | depth + 1 => 4 * whorlIterate trackRoot depth + 1

theorem whorlIterate_succ (trackRoot depth : Nat) :
    whorlIterate trackRoot (depth + 1) = whorlStep (whorlIterate trackRoot depth) := rfl

theorem whorlIterate_one (trackRoot : Nat) : whorlIterate trackRoot 1 = whorlStep trackRoot := rfl

/-- Closed form: `whorlIterate trackRoot depth = 4 ^ depth * trackRoot + (4 ^ depth - 1) / 3`. -/
theorem whorlIterate_closed_form (trackRoot depth : Nat) :
    3 * whorlIterate trackRoot depth + 1 = 4 ^ depth * (3 * trackRoot + 1) := by
  induction depth with
  | zero =>
    simp only [whorlIterate, Nat.pow_zero, Nat.one_mul]
  | succ depth ih =>
    show 3 * (4 * whorlIterate trackRoot depth + 1) + 1 = 4 ^ (depth + 1) * (3 * trackRoot + 1)
    have hPow : 4 ^ (depth + 1) = 4 * 4 ^ depth := by
      rw [Nat.pow_succ]; ac_rfl
    rw [hPow]
    have hAssoc : 4 * 4 ^ depth * (3 * trackRoot + 1) = 4 * (4 ^ depth * (3 * trackRoot + 1)) := by
      ac_rfl
    rw [hAssoc, ← ih]
    omega

/-- A track root is an odd number that is not a blue seed: a short shoot or a long shoot. -/
def isTrackRoot (trackRoot : Nat) : Prop :=
  isOdd trackRoot ∧ ¬ isSeed trackRoot

theorem isTrackRoot_iff (trackRoot : Nat) :
    isTrackRoot trackRoot ↔ isShortShoot trackRoot ∨ isLongShoot trackRoot := by
  unfold isTrackRoot isOdd isSeed isShortShoot isLongShoot
  omega

/-- Every whorl step of an odd number is a blue seed, so every iterate at depth ≥ 1 is a seed. -/
theorem whorlIterate_isSeed_of_isOdd {trackRoot depth : Nat}
    (hOdd : isOdd trackRoot) (hDepth : depth ≥ 1) :
    isSeed (whorlIterate trackRoot depth) := by
  obtain ⟨earlier, rfl⟩ : ∃ earlier, depth = earlier + 1 := ⟨depth - 1, by omega⟩
  rw [whorlIterate_succ]
  apply whorlStep_isSeed_of_isOdd
  clear hDepth
  induction earlier with
  | zero => exact hOdd
  | succ earlier ih =>
    rw [whorlIterate_succ]
    unfold isOdd at ih ⊢
    unfold whorlStep
    omega

/-- Going down one whorl step from a seed gives its bearer. -/
theorem bearerOfSeed_whorlIterate_succ (trackRoot depth : Nat) :
    bearerOfSeed (whorlIterate trackRoot (depth + 1)) = whorlIterate trackRoot depth := by
  rw [whorlIterate_succ, bearerOfSeed_whorlStep]

/-- The number of whorl steps down from `node` until a non-seed is reached. -/
def trackDepth (node : Nat) : Nat :=
  if hSeed : node % 8 = 5 then
    trackDepth (bearerOfSeed node) + 1
  else
    0
termination_by node
decreasing_by
  have hSeed' : isSeed node := hSeed
  unfold isSeed at hSeed'
  unfold bearerOfSeed
  omega

/-- The track root reached by going down whorl steps from `node` until a non-seed. -/
def trackRootOf (node : Nat) : Nat :=
  if node % 8 = 5 then
    trackRootOf (bearerOfSeed node)
  else
    node
termination_by node
decreasing_by
  have hSeed' : node % 8 = 5 := by assumption
  unfold isSeed at hSeed'
  unfold bearerOfSeed
  omega

theorem trackDepth_of_not_seed {node : Nat} (hNot : ¬ isSeed node) : trackDepth node = 0 := by
  have hNot' : ¬ node % 8 = 5 := hNot
  rw [trackDepth]
  simp [hNot']

theorem trackRootOf_of_not_seed {node : Nat} (hNot : ¬ isSeed node) : trackRootOf node = node := by
  have hNot' : ¬ node % 8 = 5 := hNot
  rw [trackRootOf]
  simp [hNot']

theorem trackDepth_of_seed {node : Nat} (hSeed : isSeed node) :
    trackDepth node = trackDepth (bearerOfSeed node) + 1 := by
  have hSeed' : node % 8 = 5 := hSeed
  rw [trackDepth]
  simp [hSeed']

theorem trackRootOf_of_seed {node : Nat} (hSeed : isSeed node) :
    trackRootOf node = trackRootOf (bearerOfSeed node) := by
  have hSeed' : node % 8 = 5 := hSeed
  rw [trackRootOf]
  simp [hSeed']

/-- Every blue seed has depth at least 1. -/
theorem trackDepth_pos_of_isSeed {seed : Nat} (hSeed : isSeed seed) : trackDepth seed ≥ 1 := by
  rw [trackDepth_of_seed hSeed]
  omega

/-- The track root of an odd number is a track root. -/
theorem trackRootOf_isTrackRoot {node : Nat} (hOdd : isOdd node) :
    isTrackRoot (trackRootOf node) := by
  induction node using Nat.strongRecOn with
  | ind node ih =>
    by_cases hSeed : isSeed node
    · rw [trackRootOf_of_seed hSeed]
      apply ih
      · unfold isSeed at hSeed
        unfold bearerOfSeed
        omega
      · exact bearerOfSeed_isOdd_of_isSeed hSeed
    · rw [trackRootOf_of_not_seed hSeed]
      exact ⟨hOdd, hSeed⟩

/-- Reconstruction: every odd number is the iterate of its track root at its track depth. -/
theorem whorlIterate_trackRootOf_trackDepth {node : Nat} (hOdd : isOdd node) :
    whorlIterate (trackRootOf node) (trackDepth node) = node := by
  induction node using Nat.strongRecOn with
  | ind node ih =>
    by_cases hSeed : isSeed node
    · rw [trackRootOf_of_seed hSeed, trackDepth_of_seed hSeed, whorlIterate_succ,
        ih (bearerOfSeed node) (by unfold isSeed at hSeed; unfold bearerOfSeed; omega)
          (bearerOfSeed_isOdd_of_isSeed hSeed)]
      exact whorlStep_bearerOfSeed hSeed
    · rw [trackRootOf_of_not_seed hSeed, trackDepth_of_not_seed hSeed]
      rfl

/-- The track depth counts exactly the whorl steps: it is invariant under one upward whorl step
from an odd node, increasing by one. -/
theorem trackDepth_whorlStep {node : Nat} (_hOdd : isOdd node) :
    trackDepth (whorlStep node) = trackDepth node + 1 := by
  have hSeed : isSeed (whorlStep node) := whorlStep_isSeed_of_isOdd _hOdd
  rw [trackDepth_of_seed hSeed, bearerOfSeed_whorlStep]

theorem trackRootOf_whorlStep {node : Nat} (_hOdd : isOdd node) :
    trackRootOf (whorlStep node) = trackRootOf node := by
  have hSeed : isSeed (whorlStep node) := whorlStep_isSeed_of_isOdd _hOdd
  rw [trackRootOf_of_seed hSeed, bearerOfSeed_whorlStep]

/-- Iterates of a track root recover the track root and the depth. -/
theorem trackRootOf_whorlIterate {trackRoot : Nat} (hRoot : isTrackRoot trackRoot) (depth : Nat) :
    trackRootOf (whorlIterate trackRoot depth) = trackRoot ∧
      trackDepth (whorlIterate trackRoot depth) = depth := by
  induction depth with
  | zero =>
    show trackRootOf trackRoot = trackRoot ∧ trackDepth trackRoot = 0
    rw [trackRootOf_of_not_seed hRoot.2, trackDepth_of_not_seed hRoot.2]
    exact ⟨rfl, rfl⟩
  | succ depth ih =>
    have hOddIter : isOdd (whorlIterate trackRoot depth) := by
      cases depth with
      | zero => exact hRoot.1
      | succ earlier =>
        have hSeed := whorlIterate_isSeed_of_isOdd (trackRoot := trackRoot) (depth := earlier + 1)
          hRoot.1 (by omega)
        unfold isSeed at hSeed
        unfold isOdd
        omega
    rw [whorlIterate_succ, trackRootOf_whorlStep hOddIter, trackDepth_whorlStep hOddIter,
      ih.1, ih.2]
    exact ⟨rfl, rfl⟩

/-- Existence (zero gaps): every blue seed comes from a track root at finite depth ≥ 1. -/
theorem blueSeed_trackRoot_exists {seed : Nat} (hSeed : isSeed seed) :
    ∃ trackRoot depth : Nat,
      isTrackRoot trackRoot ∧ depth ≥ 1 ∧ whorlIterate trackRoot depth = seed := by
  have hOdd : isOdd seed := by
    unfold isSeed at hSeed; unfold isOdd; omega
  exact ⟨trackRootOf seed, trackDepth seed, trackRootOf_isTrackRoot hOdd,
    trackDepth_pos_of_isSeed hSeed, whorlIterate_trackRootOf_trackDepth hOdd⟩

/-- Uniqueness (zero overlaps): the track root and depth of a blue seed are unique. -/
theorem blueSeed_trackRoot_unique {seed trackRoot₁ depth₁ trackRoot₂ depth₂ : Nat}
    (hRoot₁ : isTrackRoot trackRoot₁) (hRoot₂ : isTrackRoot trackRoot₂)
    (hEq₁ : whorlIterate trackRoot₁ depth₁ = seed)
    (hEq₂ : whorlIterate trackRoot₂ depth₂ = seed) :
    trackRoot₁ = trackRoot₂ ∧ depth₁ = depth₂ := by
  obtain ⟨hRootR₁, hDepthR₁⟩ := trackRootOf_whorlIterate hRoot₁ depth₁
  obtain ⟨hRootR₂, hDepthR₂⟩ := trackRootOf_whorlIterate hRoot₂ depth₂
  rw [hEq₁] at hRootR₁ hDepthR₁
  rw [hEq₂] at hRootR₂ hDepthR₂
  exact ⟨by omega, by omega⟩

/-- Track-root finite-depth bijection, combined statement. -/
theorem blueSeed_trackRoot_bijection {seed : Nat} (hSeed : isSeed seed) :
    ∃ trackRoot depth : Nat,
      (isShortShoot trackRoot ∨ isLongShoot trackRoot) ∧ depth ≥ 1 ∧
        whorlIterate trackRoot depth = seed ∧
      ∀ otherRoot otherDepth : Nat,
        (isShortShoot otherRoot ∨ isLongShoot otherRoot) → otherDepth ≥ 1 →
          whorlIterate otherRoot otherDepth = seed →
            otherRoot = trackRoot ∧ otherDepth = depth := by
  obtain ⟨trackRoot, depth, hRoot, hDepth, hEq⟩ := blueSeed_trackRoot_exists hSeed
  refine ⟨trackRoot, depth, (isTrackRoot_iff trackRoot).1 hRoot, hDepth, hEq, ?_⟩
  intro otherRoot otherDepth hOtherRoot _ hOtherEq
  exact blueSeed_trackRoot_unique ((isTrackRoot_iff otherRoot).2 hOtherRoot) hRoot hOtherEq hEq

end LeanStructural
