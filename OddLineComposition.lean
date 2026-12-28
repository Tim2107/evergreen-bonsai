import RedRunsByStart
import GreenRunsByStart
import BlueSeedsTrackRoot

/-!
# Odd Line Composition: Every Odd Number Above 1 Belongs to Exactly One Limb Category

- **Premise 1**: the three-way partition of odd numbers into short shoots, long shoots, and
  blue seeds (exhaustive and pairwise disjoint), proved in `RedRunsByStart`.
- **Premise 2**: the three per-class bijections: `RedRunsByStart` for all short shoots,
  `GreenRunsByStart` for all long shoots above 1, and `BlueSeedsTrackRoot` for all blue seeds.
- **Premise 3** (explicit hypothesis): a family of limb categories whose constituent classes
  exhaust and disjointly cover (a) all red run coordinates, (b) all green run coordinates, and
  (c) all blue seeds.
- **Conclusion**: every odd number `node > 1` belongs to one and only one limb category.
-/

namespace LeanStructural

/-! ## Coordinates -/

/-- Coordinates `(runLength, stepIndex, coprimeFactor)` of a node inside a maximal red segment. -/
structure RedRunCoord where
  runLength : Nat
  stepIndex : Nat
  coprimeFactor : Nat
  lengthAtLeastOne : runLength ≥ 1
  stepInsideRun : stepIndex < runLength
  factorCoprimeToSix : coprimeToSix coprimeFactor

/-- The odd number at given red run coordinates. -/
def RedRunCoord.node (coord : RedRunCoord) : Nat :=
  redRunNode coord.runLength coord.stepIndex coord.coprimeFactor

/-- Coordinates `(basePower, runLength, stepIndex, coprimeFactor)` of a node inside a maximal
green segment. -/
structure GreenRunCoord where
  basePower : Nat
  runLength : Nat
  stepIndex : Nat
  coprimeFactor : Nat
  basePowerValid : validGreenBasePower basePower
  lengthAtLeastOne : runLength ≥ 1
  stepInsideRun : stepIndex < runLength
  factorCoprimeToSix : coprimeToSix coprimeFactor

/-- The odd number at given green run coordinates. -/
def GreenRunCoord.node (coord : GreenRunCoord) : Nat :=
  greenRunNode coord.basePower coord.runLength coord.stepIndex coord.coprimeFactor

/-- A blue seed, as a constituent of the seed class. -/
structure BlueSeed where
  seed : Nat
  isBlueSeed : isSeed seed

/-! ## Premise 2 restated on coordinates: existence and uniqueness -/

/-- Every short shoot has red run coordinates. -/
theorem redRunCoord_exists {node : Nat} (hShort : isShortShoot node) :
    ∃ coord : RedRunCoord, coord.node = node := by
  obtain ⟨runLength, stepIndex, coprimeFactor, hLength, hStep, hCoprime, hEq⟩ :=
    redRunNode_exists_of_isShortShoot hShort
  exact ⟨⟨runLength, stepIndex, coprimeFactor, hLength, hStep, hCoprime⟩, hEq⟩

/-- Red run coordinates are unique (zero overlaps). -/
theorem redRunCoord_unique {coord₁ coord₂ : RedRunCoord} (hEq : coord₁.node = coord₂.node) :
    coord₁ = coord₂ := by
  obtain ⟨runLength₁, stepIndex₁, coprimeFactor₁, hLength₁, hStep₁, hCoprime₁⟩ := coord₁
  obtain ⟨runLength₂, stepIndex₂, coprimeFactor₂, hLength₂, hStep₂, hCoprime₂⟩ := coord₂
  obtain ⟨hLength, hStep, hFactor⟩ := redRunNode_unique hLength₁ hLength₂ hStep₁ hStep₂
    hCoprime₁ hCoprime₂ hEq
  subst hLength; subst hStep; subst hFactor
  rfl

/-- Every red run coordinate is a short shoot. -/
theorem redRunCoord_node_isShortShoot (coord : RedRunCoord) : isShortShoot coord.node :=
  redRunNode_isShortShoot coord.factorCoprimeToSix.2.1 coord.factorCoprimeToSix.1

/-- Every long shoot above 1 has green run coordinates. -/
theorem greenRunCoord_exists {node : Nat} (hGt : node > 1) (hLong : isLongShoot node) :
    ∃ coord : GreenRunCoord, coord.node = node := by
  obtain ⟨basePower, runLength, stepIndex, coprimeFactor, hBase, hLength, hStep, hCoprime, hEq⟩ :=
    greenRunNode_exists_of_isLongShoot hGt hLong
  exact ⟨⟨basePower, runLength, stepIndex, coprimeFactor, hBase, hLength, hStep, hCoprime⟩, hEq⟩

/-- Green run coordinates are unique (zero overlaps). -/
theorem greenRunCoord_unique {coord₁ coord₂ : GreenRunCoord} (hEq : coord₁.node = coord₂.node) :
    coord₁ = coord₂ := by
  obtain ⟨basePower₁, runLength₁, stepIndex₁, coprimeFactor₁, hBase₁, hLength₁, hStep₁, hCoprime₁⟩ :=
    coord₁
  obtain ⟨basePower₂, runLength₂, stepIndex₂, coprimeFactor₂, hBase₂, hLength₂, hStep₂, hCoprime₂⟩ :=
    coord₂
  obtain ⟨hBase, hLength, hStep, hFactor⟩ := greenRunNode_unique hBase₁ hBase₂ hStep₁ hStep₂
    hCoprime₁ hCoprime₂ hEq
  subst hBase; subst hLength; subst hStep; subst hFactor
  rfl

/-- Every green run coordinate is a long shoot above 1. -/
theorem greenRunCoord_node_isLongShoot (coord : GreenRunCoord) :
    isLongShoot coord.node ∧ coord.node > 1 :=
  greenRunNode_isLongShoot coord.basePowerValid coord.factorCoprimeToSix

/-- Every blue seed has a unique track root and finite depth ≥ 1 (restated). -/
theorem blueSeed_coord_exists_unique {node : Nat} (hSeed : isSeed node) :
    ∃ trackRoot depth : Nat,
      (isShortShoot trackRoot ∨ isLongShoot trackRoot) ∧ depth ≥ 1 ∧
        whorlIterate trackRoot depth = node ∧
      ∀ otherRoot otherDepth : Nat,
        (isShortShoot otherRoot ∨ isLongShoot otherRoot) → otherDepth ≥ 1 →
          whorlIterate otherRoot otherDepth = node →
            otherRoot = trackRoot ∧ otherDepth = depth :=
  blueSeed_trackRoot_bijection hSeed

/-! ## Premise 3: limb categories covering the three constituent classes -/

/-- A family of limb categories. Each category has its constituent red run coordinates,
green run coordinates, and blue seeds. The laws say that these constituents exhaust and
disjointly cover each of the three classes. -/
structure LimbCategoryFamily where
  Category : Type
  redMember : Category → RedRunCoord → Prop
  greenMember : Category → GreenRunCoord → Prop
  seedMember : Category → BlueSeed → Prop
  redExhaustive : ∀ coord : RedRunCoord, ∃ category, redMember category coord
  redDisjoint : ∀ coord : RedRunCoord, ∀ category₁ category₂,
    redMember category₁ coord → redMember category₂ coord → category₁ = category₂
  greenExhaustive : ∀ coord : GreenRunCoord, ∃ category, greenMember category coord
  greenDisjoint : ∀ coord : GreenRunCoord, ∀ category₁ category₂,
    greenMember category₁ coord → greenMember category₂ coord → category₁ = category₂
  seedExhaustive : ∀ blueSeed : BlueSeed, ∃ category, seedMember category blueSeed
  seedDisjoint : ∀ blueSeed : BlueSeed, ∀ category₁ category₂,
    seedMember category₁ blueSeed → seedMember category₂ blueSeed → category₁ = category₂

/-- An odd number belongs to a limb category when it is one of that category's constituents:
a red run coordinate node, a green run coordinate node, or a blue seed of that category. -/
def LimbCategoryFamily.belongs (family : LimbCategoryFamily) (category : family.Category)
    (node : Nat) : Prop :=
  (∃ coord : RedRunCoord, family.redMember category coord ∧ coord.node = node) ∨
  (∃ coord : GreenRunCoord, family.greenMember category coord ∧ coord.node = node) ∨
  (∃ blueSeed : BlueSeed, family.seedMember category blueSeed ∧ blueSeed.seed = node)

/-! ## Composition theorem -/

/-- Existence: every odd number above 1 belongs to some limb category. -/
theorem oddLine_composition_exists (family : LimbCategoryFamily) {node : Nat}
    (hOdd : isOdd node) (hGt : node > 1) :
    ∃ category : family.Category, family.belongs category node := by
  rcases odd_shortShoot_or_longShoot_or_seed hOdd with hShort | hLong | hSeed
  · obtain ⟨coord, hNode⟩ := redRunCoord_exists hShort
    obtain ⟨category, hMember⟩ := family.redExhaustive coord
    exact ⟨category, Or.inl ⟨coord, hMember, hNode⟩⟩
  · obtain ⟨coord, hNode⟩ := greenRunCoord_exists hGt hLong
    obtain ⟨category, hMember⟩ := family.greenExhaustive coord
    exact ⟨category, Or.inr (Or.inl ⟨coord, hMember, hNode⟩)⟩
  · obtain ⟨category, hMember⟩ := family.seedExhaustive ⟨node, hSeed⟩
    exact ⟨category, Or.inr (Or.inr ⟨⟨node, hSeed⟩, hMember, rfl⟩)⟩

/-- A node belonging through a red coordinate is a short shoot. -/
theorem belongs_red_isShortShoot {family : LimbCategoryFamily} {category : family.Category}
    {node : Nat} {coord : RedRunCoord} (_hMember : family.redMember category coord)
    (hNode : coord.node = node) : isShortShoot node := by
  rw [← hNode]
  exact redRunCoord_node_isShortShoot coord

/-- A node belonging through a green coordinate is a long shoot. -/
theorem belongs_green_isLongShoot {family : LimbCategoryFamily} {category : family.Category}
    {node : Nat} {coord : GreenRunCoord} (_hMember : family.greenMember category coord)
    (hNode : coord.node = node) : isLongShoot node := by
  rw [← hNode]
  exact (greenRunCoord_node_isLongShoot coord).1

/-- Uniqueness: an odd number belongs to at most one limb category. -/
theorem oddLine_composition_unique (family : LimbCategoryFamily) {node : Nat}
    {category₁ category₂ : family.Category}
    (hBelongs₁ : family.belongs category₁ node) (hBelongs₂ : family.belongs category₂ node) :
    category₁ = category₂ := by
  rcases hBelongs₁ with ⟨coord₁, hMember₁, hNode₁⟩ | ⟨coord₁, hMember₁, hNode₁⟩ |
      ⟨blueSeed₁, hMember₁, hNode₁⟩
  · have hShort : isShortShoot node := belongs_red_isShortShoot hMember₁ hNode₁
    rcases hBelongs₂ with ⟨coord₂, hMember₂, hNode₂⟩ | ⟨coord₂, hMember₂, hNode₂⟩ |
        ⟨blueSeed₂, hMember₂, hNode₂⟩
    · have hCoord : coord₁ = coord₂ := redRunCoord_unique (hNode₁.trans hNode₂.symm)
      subst hCoord
      exact family.redDisjoint coord₁ category₁ category₂ hMember₁ hMember₂
    · exact absurd (belongs_green_isLongShoot hMember₂ hNode₂) (shortShoot_not_longShoot hShort)
    · have hSeed : isSeed node := hNode₂ ▸ blueSeed₂.isBlueSeed
      exact absurd hSeed (shortShoot_not_seed hShort)
  · have hLong : isLongShoot node := belongs_green_isLongShoot hMember₁ hNode₁
    rcases hBelongs₂ with ⟨coord₂, hMember₂, hNode₂⟩ | ⟨coord₂, hMember₂, hNode₂⟩ |
        ⟨blueSeed₂, hMember₂, hNode₂⟩
    · exact absurd hLong (shortShoot_not_longShoot (belongs_red_isShortShoot hMember₂ hNode₂))
    · have hCoord : coord₁ = coord₂ := greenRunCoord_unique (hNode₁.trans hNode₂.symm)
      subst hCoord
      exact family.greenDisjoint coord₁ category₁ category₂ hMember₁ hMember₂
    · have hSeed : isSeed node := hNode₂ ▸ blueSeed₂.isBlueSeed
      exact absurd hSeed (longShoot_not_seed hLong)
  · have hSeed : isSeed node := hNode₁ ▸ blueSeed₁.isBlueSeed
    rcases hBelongs₂ with ⟨coord₂, hMember₂, hNode₂⟩ | ⟨coord₂, hMember₂, hNode₂⟩ |
        ⟨blueSeed₂, hMember₂, hNode₂⟩
    · exact absurd hSeed (shortShoot_not_seed (belongs_red_isShortShoot hMember₂ hNode₂))
    · exact absurd hSeed (longShoot_not_seed (belongs_green_isLongShoot hMember₂ hNode₂))
    · have hBlueSeed : blueSeed₁ = blueSeed₂ := by
        obtain ⟨seed₁, hSeed₁⟩ := blueSeed₁
        obtain ⟨seed₂, hSeed₂⟩ := blueSeed₂
        have : seed₁ = seed₂ := hNode₁.trans hNode₂.symm
        subst this
        rfl
      subst hBlueSeed
      exact family.seedDisjoint blueSeed₁ category₁ category₂ hMember₁ hMember₂

/-- **Composition theorem**: given a family of limb categories whose constituents exhaust and
disjointly cover all red run coordinates, all green run coordinates, and all blue seeds,
every odd number `node > 1` belongs to one and only one limb category. -/
theorem oddLine_composition (family : LimbCategoryFamily) {node : Nat}
    (hOdd : isOdd node) (hGt : node > 1) :
    ∃ category : family.Category,
      family.belongs category node ∧
        ∀ otherCategory : family.Category, family.belongs otherCategory node →
          otherCategory = category := by
  obtain ⟨category, hBelongs⟩ := oddLine_composition_exists family hOdd hGt
  exact ⟨category, hBelongs, fun _ hOther => oddLine_composition_unique family hOther hBelongs⟩

/-- The trunk `1` is the only odd number not covered: it is a long shoot, but not above 1. -/
theorem trunk_one_isLongShoot_not_above_one : isOdd 1 ∧ isLongShoot 1 ∧ ¬ (1 > 1) := by
  unfold isOdd isLongShoot
  omega


/-! ## Range-bounded coverage implies every blue seed terminates at a vine

A blue seed **terminates at a vine within \`maxSteps\` steps** when some limb word of length at
most \`maxSteps\` leads from it to a vine (\`followLimbToVine\`, from \`LimbWords\`). A dormant seed
(a blue seed that is itself a vine, e.g. \`21\`) terminates in \`0\` steps via the empty word.

The theorems below are **conditional**: they show that range-bounded coverage (for every range,
some step budget makes every surviving blue seed lie above that range) implies that every blue
seed terminates. They do **not** prove the range-bounded hypothesis itself.
-/

/-- The blue seed \`seed\` terminates at a vine within \`maxSteps\` steps: some limb word of length
at most \`maxSteps\` leads from \`seed\` to a vine. -/
def seedTerminatesAtVineWithin (seed maxSteps : Nat) : Prop :=
  ∃ word : LimbWord, word.length ≤ maxSteps ∧ followLimbToVine word seed

/-- The blue seed \`seed\` terminates at a vine in finitely many steps. -/
def seedTerminatesAtVine (seed : Nat) : Prop :=
  ∃ maxSteps, seedTerminatesAtVineWithin seed maxSteps

/-- The blue seed \`seed\` survives \`maxSteps\` steps without hitting a vine. -/
def seedSurvivesSteps (seed maxSteps : Nat) : Prop :=
  isSeed seed ∧ ¬ seedTerminatesAtVineWithin seed maxSteps

/-- A dormant seed (blue seed divisible by 3) terminates at a vine in 0 steps. -/
theorem dormantSeed_terminates_zero {seed : Nat} (hSeed : isSeed seed) (hVine : isVine seed) :
    seedTerminatesAtVineWithin seed 0 :=
  ⟨[], Nat.le_refl 0, hSeed, seed, rfl, hVine⟩

/-- Range-bounded coverage, termination form: for every range bound there is a step budget such
that every blue seed up to the range bound terminates within that budget. -/
def rangeBoundedCoverage : Prop :=
  ∀ rangeBound : Nat, ∃ maxSteps : Nat, ∀ seed : Nat,
    isSeed seed → seed ≤ rangeBound → seedTerminatesAtVineWithin seed maxSteps

/-- Range-bounded coverage, survivor form: for every range bound there is a step budget such
that every blue seed surviving that budget lies strictly above the range bound. -/
def rangeBoundedSurvival : Prop :=
  ∀ rangeBound : Nat, ∃ maxSteps : Nat, ∀ seed : Nat,
    seedSurvivesSteps seed maxSteps → seed > rangeBound

/-- The termination form and the survivor form of range-bounded coverage are equivalent. -/
theorem rangeBoundedCoverage_iff_rangeBoundedSurvival :
    rangeBoundedCoverage ↔ rangeBoundedSurvival := by
  constructor
  · intro hCoverage rangeBound
    obtain ⟨maxSteps, hSteps⟩ := hCoverage rangeBound
    refine ⟨maxSteps, ?_⟩
    intro seed hSurvives
    apply Nat.lt_of_not_ge
    intro hLe
    exact hSurvives.2 (hSteps seed hSurvives.1 hLe)
  · intro hSurvival rangeBound
    obtain ⟨maxSteps, hSteps⟩ := hSurvival rangeBound
    refine ⟨maxSteps, ?_⟩
    intro seed hSeed hLe
    apply Classical.byContradiction
    intro hNot
    have hGt : seed > rangeBound := hSteps seed ⟨hSeed, hNot⟩
    omega

/-- **Range-bounded coverage implies every blue seed terminates at a vine.**
If for every range bound there is a step budget such that every blue seed up to the range bound
terminates within that budget, then every blue seed terminates at a vine in finitely many steps.
(The hypothesis is assumed, not proved here.) -/
theorem range_bounded_coverage_implies_all_seeds_terminate
    (hCoverage : rangeBoundedCoverage) :
    ∀ seed : Nat, isSeed seed → seedTerminatesAtVine seed := by
  intro seed hSeed
  obtain ⟨maxSteps, hSteps⟩ := hCoverage seed
  exact ⟨maxSteps, hSteps seed hSeed (Nat.le_refl seed)⟩

/-- Survivor form of the same implication: if every surviving blue seed is pushed above every
range bound by some step budget, then every blue seed terminates at a vine. -/
theorem range_bounded_survival_implies_all_seeds_terminate
    (hSurvival : rangeBoundedSurvival) :
    ∀ seed : Nat, isSeed seed → seedTerminatesAtVine seed :=
  range_bounded_coverage_implies_all_seeds_terminate
    (rangeBoundedCoverage_iff_rangeBoundedSurvival.mpr hSurvival)

/-! ### The deterministic forward limb walk -/

/-- One deterministic forward limb step: short shoot \`R\` when \`node ≡ 2 (mod 3)\`, long shoot
\`G\` otherwise (defined when \`node ≡ 1 (mod 3)\` and \`node ≥ 5\`), and \`none\` at a vine. -/
def limbForwardStep (node : Nat) : Option Nat :=
  if node % 3 = 2 then shortShoot node else longShoot node

theorem limbForwardStep_short {node : Nat} (h : node % 3 = 2) :
    limbForwardStep node = shortShoot node := by
  simp [limbForwardStep, h]

theorem limbForwardStep_long {node : Nat} (h : node % 3 ≠ 2) :
    limbForwardStep node = longShoot node := by
  simp [limbForwardStep, h]

/-- The node reached after \`steps\` forward limb steps, staying put once no forward step exists. -/
def limbWalk (node : Nat) : Nat → Nat
  | 0 => node
  | steps + 1 =>
    match limbForwardStep (limbWalk node steps) with
    | some next => next
    | none => limbWalk node steps

theorem limbWalk_succ (node steps : Nat) :
    limbWalk node (steps + 1) =
      match limbForwardStep (limbWalk node steps) with
      | some next => next
      | none => limbWalk node steps := rfl

/-- The node hits a vine within \`steps\` forward limb steps. -/
def hitsVineWithin (node steps : Nat) : Prop :=
  ∃ stepIndex, stepIndex ≤ steps ∧ isVine (limbWalk node stepIndex)

/-- Every blue seed is at least 5. -/
theorem seed_ge_five {seed : Nat} (hSeed : isSeed seed) : seed ≥ 5 := by
  unfold isSeed at hSeed
  omega

/-- Every blue seed is odd. -/
theorem seed_odd {seed : Nat} (hSeed : isSeed seed) : seed % 2 = 1 := by
  unfold isSeed at hSeed
  omega

/-- A short shoot of a node \`≥ 3\` is odd and \`≥ 3\`. -/
theorem shortShootRaw_odd_ge_three {node : Nat} (hSrc : isShortShootSource node) (_hGe : node ≥ 3) :
    shortShootRaw node % 2 = 1 ∧ shortShootRaw node ≥ 3 := by
  have hEq := shortShootRaw_eq_exact hSrc
  unfold isShortShootSource at hSrc
  omega

/-- A long shoot of a long-shoot source is odd and \`≥ 3\`. -/
theorem longShootRaw_odd_ge_three {node : Nat} (hSrc : isLongShootSource node) :
    longShootRaw node % 2 = 1 ∧ longShootRaw node ≥ 3 := by
  have hEq := longShootRaw_eq_exact hSrc
  unfold isLongShootSource at hSrc
  omega

/-- Along the walk from an odd node \`≥ 3\`, every node stays odd and \`≥ 3\`. -/
theorem limbWalk_odd_ge_three {node : Nat} (hOdd : node % 2 = 1) (hGe : node ≥ 3) :
    ∀ steps, limbWalk node steps % 2 = 1 ∧ limbWalk node steps ≥ 3 := by
  intro steps
  induction steps with
  | zero => exact ⟨hOdd, hGe⟩
  | succ steps ih =>
    rw [limbWalk_succ]
    cases hStep : limbForwardStep (limbWalk node steps) with
    | none => exact ih
    | some next =>
      by_cases hMod : limbWalk node steps % 3 = 2
      · rw [limbForwardStep_short hMod] at hStep
        rw [shortShoot_some_iff] at hStep
        obtain ⟨hSrc, hNext⟩ := hStep
        subst hNext
        exact shortShootRaw_odd_ge_three hSrc ih.2
      · rw [limbForwardStep_long hMod] at hStep
        rw [longShoot_some_iff] at hStep
        obtain ⟨hSrc, hNext⟩ := hStep
        subst hNext
        exact longShootRaw_odd_ge_three hSrc

/-- An odd node \`≥ 3\` that is not a vine has a forward limb step. -/
theorem limbForwardStep_some_of_not_vine {node : Nat} (hOdd : node % 2 = 1) (hGe : node ≥ 3)
    (hNot : ¬ isVine node) : ∃ next, limbForwardStep node = some next := by
  unfold isVine at hNot
  by_cases hMod : node % 3 = 2
  · refine ⟨shortShootRaw node, ?_⟩
    rw [limbForwardStep_short hMod]
    unfold shortShoot
    have hCond : node % 2 = 1 ∧ node % 3 = 2 := ⟨hOdd, hMod⟩
    simp [hCond]
  · have hMod1 : node % 3 = 1 := by omega
    have hFive : node ≥ 5 := by omega
    refine ⟨longShootRaw node, ?_⟩
    rw [limbForwardStep_long hMod]
    unfold longShoot
    have hCond : node % 2 = 1 ∧ node % 3 = 1 ∧ node ≥ 5 := ⟨hOdd, hMod1, hFive⟩
    simp [hCond]

/-- A vine has no forward limb step. -/
theorem limbForwardStep_none_of_vine {node : Nat} (hVine : isVine node) :
    limbForwardStep node = none := by
  unfold limbForwardStep
  split
  · exact vine_no_shortShoot hVine
  · exact vine_no_longShoot hVine

/-- Once a vine is hit, all later walk nodes are that vine. -/
theorem limbWalk_later_eq_of_vine {node stepIndex : Nat}
    (hVine : isVine (limbWalk node stepIndex)) :
    ∀ extra, limbWalk node (stepIndex + extra) = limbWalk node stepIndex := by
  intro extra
  induction extra with
  | zero => rfl
  | succ extra ih =>
    rw [← Nat.add_assoc, limbWalk_succ, ih, limbForwardStep_none_of_vine hVine]

/-! ### Words versus the walk -/

/-- The limb word read off the deterministic walk for \`steps\` steps. -/
def walkWord (node : Nat) : Nat → LimbWord
  | 0 => []
  | steps + 1 =>
    walkWord node steps ++
      [if limbWalk node steps % 3 = 2 then SegmentStep.shortStep else SegmentStep.longStep]

theorem walkWord_length (node steps : Nat) : (walkWord node steps).length = steps := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
    simp [walkWord, ih]

/-- If no node before step \`steps\` is a vine, following the walk word reaches the walk node. -/
theorem followWord_walkWord {node : Nat} (hOdd : node % 2 = 1) (hGe : node ≥ 3) :
    ∀ steps, (∀ stepIndex, stepIndex < steps → ¬ isVine (limbWalk node stepIndex)) →
      followWord (walkWord node steps) node = some (limbWalk node steps) := by
  intro steps
  induction steps with
  | zero => intro _; rfl
  | succ steps ih =>
    intro hNoVine
    have ihApplied := ih (fun stepIndex hLt => hNoVine stepIndex (Nat.lt_succ_of_lt hLt))
    have hNotVine : ¬ isVine (limbWalk node steps) := hNoVine steps (Nat.lt_succ_self steps)
    have hWalk := limbWalk_odd_ge_three hOdd hGe steps
    obtain ⟨next, hNext⟩ := limbForwardStep_some_of_not_vine hWalk.1 hWalk.2 hNotVine
    have hSucc : limbWalk node (steps + 1) = next := by
      rw [limbWalk_succ, hNext]
    simp only [walkWord]
    rw [followWord_append, ihApplied]
    simp only [Option.bind_some, followWord]
    by_cases hMod : limbWalk node steps % 3 = 2
    · rw [limbForwardStep_short hMod] at hNext
      simp [hMod, applyStep, hNext, hSucc]
    · rw [limbForwardStep_long hMod] at hNext
      simp [hMod, applyStep, hNext, hSucc]

/-- One forward step of the walk agrees with any successful checked shoot step. -/
theorem limbWalk_one_of_applyStep {step : SegmentStep} {node mid : Nat}
    (hStep : applyStep step node = some mid) : limbWalk node 1 = mid := by
  rw [limbWalk_succ]
  show (match limbForwardStep (limbWalk node 0) with | some next => next | none => limbWalk node 0) = mid
  simp only [limbWalk]
  cases step with
  | shortStep =>
    simp only [applyStep] at hStep
    rw [shortShoot_some_iff] at hStep
    have hMod : node % 3 = 2 := hStep.1.2
    rw [limbForwardStep_short hMod]
    have hShort : shortShoot node = some (shortShootRaw node) :=
      shortShoot_some_iff.mpr ⟨hStep.1, rfl⟩
    rw [hShort, hStep.2]
  | longStep =>
    simp only [applyStep] at hStep
    rw [longShoot_some_iff] at hStep
    have hMod : node % 3 ≠ 2 := by
      have h1 := hStep.1.2.1
      omega
    rw [limbForwardStep_long hMod]
    have hLong : longShoot node = some (longShootRaw node) :=
      longShoot_some_iff.mpr ⟨hStep.1, rfl⟩
    rw [hLong, hStep.2]

/-- The walk shifts by one step when the first step lands on \`mid\`. -/
theorem limbWalk_shift {node mid : Nat} (hOne : limbWalk node 1 = mid) :
    ∀ steps, limbWalk node (steps + 1) = limbWalk mid steps := by
  intro steps
  induction steps with
  | zero => exact hOne
  | succ steps ih =>
    rw [show steps + 1 + 1 = (steps + 1) + 1 from rfl, limbWalk_succ, ih, limbWalk_succ]

/-- If following a word reaches a target, the walk reaches the same target after
\`word.length\` steps. -/
theorem limbWalk_of_followWord {word : LimbWord} {node target : Nat}
    (h : followWord word node = some target) :
    limbWalk node word.length = target := by
  induction word generalizing node with
  | nil =>
    simp only [followWord, Option.some.injEq] at h
    exact h
  | cons step rest ih =>
    simp only [followWord] at h
    cases hStep : applyStep step node with
    | none => simp [hStep] at h
    | some mid =>
      simp only [hStep, Option.bind_some] at h
      have hShift := limbWalk_shift (limbWalk_one_of_applyStep hStep) rest.length
      rw [List.length_cons, hShift]
      exact ih h

/-- The walk from the first step onward is the walk from the first successor. -/
theorem limbWalk_succ_start {node next : Nat} (hNext : limbForwardStep node = some next) :
    ∀ steps, limbWalk node (steps + 1) = limbWalk next steps :=
  limbWalk_shift (by rw [limbWalk_succ]; simp only [limbWalk]; rw [hNext])

/-- If a walk from an odd node `≥ 3` hits a vine within `maxSteps` steps, then some limb word of
length at most `maxSteps` leads from it to a vine. -/
theorem word_of_hitsVineWithin :
    ∀ maxSteps node, node % 2 = 1 → node ≥ 3 → hitsVineWithin node maxSteps →
    ∃ word : LimbWord, word.length ≤ maxSteps ∧
      ∃ finalNode, followWord word node = some finalNode ∧ isVine finalNode := by
  intro maxSteps
  induction maxSteps with
  | zero =>
    intro node _ _ hHit
    obtain ⟨stepIndex, hLe, hVine⟩ := hHit
    have hZero : stepIndex = 0 := Nat.le_zero.mp hLe
    subst hZero
    exact ⟨[], Nat.le_refl 0, node, rfl, hVine⟩
  | succ maxSteps ih =>
    intro node hOdd hGe hHit
    by_cases hVine : isVine node
    · exact ⟨[], Nat.zero_le _, node, rfl, hVine⟩
    · obtain ⟨next, hNext⟩ := limbForwardStep_some_of_not_vine hOdd hGe hVine
      obtain ⟨stepIndex, hLe, hVineAt⟩ := hHit
      have hNextHit : hitsVineWithin next maxSteps := by
        cases stepIndex with
        | zero => exact absurd hVineAt hVine
        | succ earlier =>
          refine ⟨earlier, Nat.le_of_succ_le_succ hLe, ?_⟩
          rw [← limbWalk_succ_start hNext earlier]
          exact hVineAt
      have hNextOdd := limbWalk_odd_ge_three hOdd hGe 1
      have hOne : limbWalk node 1 = next := by
        rw [limbWalk_succ]; simp only [limbWalk]; rw [hNext]
      rw [hOne] at hNextOdd
      obtain ⟨word, hLen, finalNode, hFollow, hFinalVine⟩ :=
        ih next hNextOdd.1 hNextOdd.2 hNextHit
      refine ⟨(if node % 3 = 2 then SegmentStep.shortStep else SegmentStep.longStep) :: word,
        ?_, finalNode, ?_, hFinalVine⟩
      · simp only [List.length_cons]
        omega
      · simp only [followWord]
        have hApply : applyStep (if node % 3 = 2 then SegmentStep.shortStep else SegmentStep.longStep) node
            = some next := by
          by_cases hMod : node % 3 = 2
          · simp only [hMod, ↓reduceIte, applyStep]
            rw [limbForwardStep_short hMod] at hNext
            exact hNext
          · simp only [hMod, ↓reduceIte, applyStep]
            rw [limbForwardStep_long hMod] at hNext
            exact hNext
        rw [hApply]
        exact hFollow

/-- Conversely, a limb word leading to a vine means the walk hits a vine within the word length. -/
theorem hitsVineWithin_of_word {node maxSteps : Nat} {word : LimbWord}
    (hLen : word.length ≤ maxSteps) {finalNode : Nat}
    (hFollow : followWord word node = some finalNode) (hVine : isVine finalNode) :
    hitsVineWithin node maxSteps :=
  ⟨word.length, hLen, by rw [limbWalk_of_followWord hFollow]; exact hVine⟩

/-- For a blue seed, terminating at a vine within \`maxSteps\` steps is the same as the
deterministic walk hitting a vine within \`maxSteps\` steps. -/
theorem seedTerminatesAtVineWithin_iff_hitsVineWithin {seed maxSteps : Nat} (hSeed : isSeed seed) :
    seedTerminatesAtVineWithin seed maxSteps ↔ hitsVineWithin seed maxSteps := by
  constructor
  · rintro ⟨word, hLen, _, finalNode, hFollow, hVine⟩
    exact hitsVineWithin_of_word hLen hFollow hVine
  · intro hHit
    obtain ⟨word, hLen, finalNode, hFollow, hVine⟩ :=
      word_of_hitsVineWithin maxSteps seed (seed_odd hSeed) (by have := seed_ge_five hSeed; omega) hHit
    exact ⟨word, hLen, hSeed, finalNode, hFollow, hVine⟩




/-! ### Modular invariance: surviving \`maxSteps\` steps depends only on the seed modulo
\`3 ^ (maxSteps + 1)\` -/

/-- Two natural numbers with the same residue modulo \`modulus\` differ by a multiple of
\`modulus\`, in one order or the other. -/
theorem eq_add_mul_of_mod_eq {modulus left right : Nat} (hMod : left % modulus = right % modulus) :
    (∃ multiplier, left = right + modulus * multiplier) ∨
      (∃ multiplier, right = left + modulus * multiplier) := by
  by_cases hLe : right ≤ left
  · left
    have hDvdMod : modulus ∣ left - right := by
      -- left - right ≡ 0
      have h1 : left = modulus * (left / modulus) + left % modulus := (Nat.div_add_mod left modulus).symm
      have h2 : right = modulus * (right / modulus) + right % modulus := (Nat.div_add_mod right modulus).symm
      have hDiff : left - right = modulus * (left / modulus) - modulus * (right / modulus) := by omega
      rw [hDiff, ← Nat.mul_sub_left_distrib]
      exact Nat.dvd_mul_right modulus _
    obtain ⟨multiplier, hMul⟩ := hDvdMod
    exact ⟨multiplier, by omega⟩
  · right
    have hLe' : left ≤ right := Nat.le_of_lt (Nat.lt_of_not_ge hLe)
    have hDvdMod : modulus ∣ right - left := by
      have h1 : left = modulus * (left / modulus) + left % modulus := (Nat.div_add_mod left modulus).symm
      have h2 : right = modulus * (right / modulus) + right % modulus := (Nat.div_add_mod right modulus).symm
      have hDiff : right - left = modulus * (right / modulus) - modulus * (left / modulus) := by omega
      rw [hDiff, ← Nat.mul_sub_left_distrib]
      exact Nat.dvd_mul_right modulus _
    obtain ⟨multiplier, hMul⟩ := hDvdMod
    exact ⟨multiplier, by omega⟩

/-- One short-shoot step carries a difference of \`3 ^ (exponent + 1)\` to a difference of
\`3 ^ exponent\`. -/
theorem shortShootRaw_shift {node shifted exponent multiplier : Nat}
    (hSrc : isShortShootSource node) (hSrcShift : isShortShootSource shifted)
    (hShift : shifted = node + 3 ^ (exponent + 1) * multiplier) :
    shortShootRaw shifted = shortShootRaw node + 3 ^ exponent * (2 * multiplier) := by
  have h1 := shortShootRaw_eq_exact hSrc
  have h2 := shortShootRaw_eq_exact hSrcShift
  have hPow : 3 ^ (exponent + 1) = 3 * 3 ^ exponent := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [hPow] at hShift
  have hMul : 3 * shortShootRaw shifted = 3 * (shortShootRaw node + 3 ^ exponent * (2 * multiplier)) := by
    rw [Nat.mul_add]
    have hA : 3 * (3 ^ exponent * (2 * multiplier)) = 2 * (3 * 3 ^ exponent * multiplier) := by
      ac_rfl
    rw [hA]
    generalize 3 ^ exponent = power at *
    omega
  exact Nat.mul_left_cancel (by decide) hMul

/-- One long-shoot step carries a difference of \`3 ^ (exponent + 1)\` to a difference of
\`3 ^ exponent\`. -/
theorem longShootRaw_shift {node shifted exponent multiplier : Nat}
    (hSrc : isLongShootSource node) (hSrcShift : isLongShootSource shifted)
    (hShift : shifted = node + 3 ^ (exponent + 1) * multiplier) :
    longShootRaw shifted = longShootRaw node + 3 ^ exponent * (4 * multiplier) := by
  have h1 := longShootRaw_eq_exact hSrc
  have h2 := longShootRaw_eq_exact hSrcShift
  have hPow : 3 ^ (exponent + 1) = 3 * 3 ^ exponent := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [hPow] at hShift
  have hMul : 3 * longShootRaw shifted = 3 * (longShootRaw node + 3 ^ exponent * (4 * multiplier)) := by
    rw [Nat.mul_add]
    have hA : 3 * (3 ^ exponent * (4 * multiplier)) = 4 * (3 * 3 ^ exponent * multiplier) := by
      ac_rfl
    rw [hA]
    generalize 3 ^ exponent = power at *
    omega
  exact Nat.mul_left_cancel (by decide) hMul

/-- A difference that is a multiple of \`3 ^ (exponent + 1)\` preserves the residue modulo 3. -/
theorem mod_three_eq_of_shift {node shifted exponent multiplier : Nat}
    (hShift : shifted = node + 3 ^ (exponent + 1) * multiplier) : shifted % 3 = node % 3 := by
  have hDvd : 3 ∣ 3 ^ (exponent + 1) := ⟨3 ^ exponent, by rw [Nat.pow_succ, Nat.mul_comm]⟩
  obtain ⟨factor, hFactor⟩ := hDvd
  rw [hShift, hFactor, Nat.mul_assoc, Nat.add_mul_mod_self_left]

/-- One deterministic step carries a difference of \`3 ^ (exponent + 1)\` to a difference of
\`3 ^ exponent\` (in the same order), for odd nodes \`≥ 3\`. -/
theorem limbForwardStep_shift {node shifted exponent multiplier : Nat}
    (hOdd : node % 2 = 1) (hGe : node ≥ 3) (hOddShift : shifted % 2 = 1) (hGeShift : shifted ≥ 3)
    (hShift : shifted = node + 3 ^ (exponent + 1) * multiplier) :
    (limbForwardStep node = none ∧ limbForwardStep shifted = none) ∨
    (∃ next nextShift multiplier', limbForwardStep node = some next ∧
      limbForwardStep shifted = some nextShift ∧
      nextShift = next + 3 ^ exponent * multiplier') := by
  have hMod3 : shifted % 3 = node % 3 := mod_three_eq_of_shift hShift
  by_cases hVine : isVine node
  · left
    have hVineShift : isVine shifted := by
      unfold isVine at *
      omega
    exact ⟨limbForwardStep_none_of_vine hVine, limbForwardStep_none_of_vine hVineShift⟩
  · right
    have hNotVineShift : ¬ isVine shifted := by
      unfold isVine at *
      omega
    obtain ⟨next, hNext⟩ := limbForwardStep_some_of_not_vine hOdd hGe hVine
    obtain ⟨nextShift, hNextShift⟩ := limbForwardStep_some_of_not_vine hOddShift hGeShift hNotVineShift
    by_cases hMod : node % 3 = 2
    · have hModShift : shifted % 3 = 2 := by omega
      rw [limbForwardStep_short hMod] at hNext
      rw [limbForwardStep_short hModShift] at hNextShift
      rw [shortShoot_some_iff] at hNext hNextShift
      refine ⟨next, nextShift, 2 * multiplier, ?_, ?_, ?_⟩
      · rw [limbForwardStep_short hMod, shortShoot_some_iff]
        exact hNext
      · rw [limbForwardStep_short hModShift, shortShoot_some_iff]
        exact hNextShift
      · rw [hNext.2, hNextShift.2]
        exact shortShootRaw_shift hNext.1 hNextShift.1 hShift
    · have hModShift : shifted % 3 ≠ 2 := by omega
      rw [limbForwardStep_long hMod] at hNext
      rw [limbForwardStep_long hModShift] at hNextShift
      rw [longShoot_some_iff] at hNext hNextShift
      refine ⟨next, nextShift, 4 * multiplier, ?_, ?_, ?_⟩
      · rw [limbForwardStep_long hMod, longShoot_some_iff]
        exact hNext
      · rw [limbForwardStep_long hModShift, longShoot_some_iff]
        exact hNextShift
      · rw [hNext.2, hNextShift.2]
        exact longShootRaw_shift hNext.1 hNextShift.1 hShift

/-- The walk carries a difference of \`3 ^ (budget + 1)\` along: after \`stepIndex ≤ budget\` steps
the two walks still differ by a multiple of \`3 ^ (budget + 1 - stepIndex)\`. -/
theorem limbWalk_shift_difference {node shifted budget multiplier : Nat}
    (hOdd : node % 2 = 1) (hGe : node ≥ 3) (hOddShift : shifted % 2 = 1) (hGeShift : shifted ≥ 3)
    (hShift : shifted = node + 3 ^ (budget + 1) * multiplier) :
    ∀ stepIndex, stepIndex ≤ budget →
      ∃ multiplier', limbWalk shifted stepIndex =
        limbWalk node stepIndex + 3 ^ (budget + 1 - stepIndex) * multiplier' := by
  intro stepIndex
  induction stepIndex with
  | zero =>
    intro _
    exact ⟨multiplier, hShift⟩
  | succ stepIndex ih =>
    intro hLe
    obtain ⟨multiplier', hPrev⟩ := ih (Nat.le_of_succ_le hLe)
    have hWalk := limbWalk_odd_ge_three hOdd hGe stepIndex
    have hWalkShift := limbWalk_odd_ge_three hOddShift hGeShift stepIndex
    have hExp : budget + 1 - stepIndex = (budget - stepIndex) + 1 := by omega
    rw [hExp] at hPrev
    rcases limbForwardStep_shift (exponent := budget - stepIndex) hWalk.1 hWalk.2
        hWalkShift.1 hWalkShift.2 hPrev with ⟨hNone, hNoneShift⟩ |
        ⟨next, nextShift, multiplier'', hNext, hNextShift, hDiff⟩
    · refine ⟨3 * multiplier', ?_⟩
      rw [limbWalk_succ, limbWalk_succ, hNone, hNoneShift, hPrev]
      have hExp3 : budget - stepIndex + 1 = (budget + 1 - (stepIndex + 1)) + 1 := by omega
      rw [hExp3, Nat.pow_succ]
      simp only []
      ac_rfl
    · refine ⟨multiplier'', ?_⟩
      rw [limbWalk_succ, limbWalk_succ, hNext, hNextShift, hDiff]
      have hExp2 : budget + 1 - (stepIndex + 1) = budget - stepIndex := by omega
      rw [hExp2]

/-- Being a vine depends only on the residue modulo 3 (for odd nodes). -/
theorem isVine_iff_of_shift {node shifted exponent multiplier : Nat}
    (hOdd : node % 2 = 1) (hOddShift : shifted % 2 = 1)
    (hShift : shifted = node + 3 ^ (exponent + 1) * multiplier) :
    isVine shifted ↔ isVine node := by
  have hMod3 := mod_three_eq_of_shift hShift
  unfold isVine
  omega

/-- Ordered version: the larger node is the smaller node plus a multiple of \`3 ^ (maxSteps + 1)\`. -/
theorem hitsVineWithin_iff_of_shift {node shifted maxSteps multiplier : Nat}
    (hOdd : node % 2 = 1) (hGe : node ≥ 3) (hOddShift : shifted % 2 = 1) (hGeShift : shifted ≥ 3)
    (hShift : shifted = node + 3 ^ (maxSteps + 1) * multiplier) :
    hitsVineWithin node maxSteps ↔ hitsVineWithin shifted maxSteps := by
  have vineAt : ∀ stepIndex, stepIndex ≤ maxSteps →
      (isVine (limbWalk shifted stepIndex) ↔ isVine (limbWalk node stepIndex)) := by
    intro stepIndex hLe
    obtain ⟨mult', hDiff⟩ :=
      limbWalk_shift_difference hOdd hGe hOddShift hGeShift hShift stepIndex hLe
    have hSplit : maxSteps + 1 - stepIndex = (maxSteps - stepIndex) + 1 := by omega
    rw [hSplit] at hDiff
    have hWalk := limbWalk_odd_ge_three hOdd hGe stepIndex
    have hWalkShift := limbWalk_odd_ge_three hOddShift hGeShift stepIndex
    exact isVine_iff_of_shift hWalk.1 hWalkShift.1 hDiff
  constructor
  · rintro ⟨stepIndex, hLe, hVine⟩
    exact ⟨stepIndex, hLe, (vineAt stepIndex hLe).mpr hVine⟩
  · rintro ⟨stepIndex, hLe, hVine⟩
    exact ⟨stepIndex, hLe, (vineAt stepIndex hLe).mp hVine⟩

/-- If two odd nodes \`≥ 3\` agree modulo \`3 ^ (maxSteps + 1)\`, then one hits a vine within
\`maxSteps\` steps exactly when the other does. -/
theorem hitsVineWithin_iff_of_mod_eq {node other maxSteps : Nat}
    (hOdd : node % 2 = 1) (hGe : node ≥ 3) (hOddOther : other % 2 = 1) (hGeOther : other ≥ 3)
    (hMod : node % 3 ^ (maxSteps + 1) = other % 3 ^ (maxSteps + 1)) :
    hitsVineWithin node maxSteps ↔ hitsVineWithin other maxSteps := by
  rcases eq_add_mul_of_mod_eq hMod with ⟨mult, h⟩ | ⟨mult, h⟩
  · exact (hitsVineWithin_iff_of_shift hOddOther hGeOther hOdd hGe h).symm
  · exact hitsVineWithin_iff_of_shift hOdd hGe hOddOther hGeOther h

/-- For blue seeds, surviving \`maxSteps\` steps depends only on the residue modulo
\`3 ^ (maxSteps + 1)\` (hence also modulo \`8 * 3 ^ (maxSteps + 1)\`). -/
theorem seedSurvivesSteps_iff_of_mod_eq {seed other maxSteps : Nat}
    (hSeed : isSeed seed) (hOther : isSeed other)
    (hMod : seed % 3 ^ (maxSteps + 1) = other % 3 ^ (maxSteps + 1)) :
    seedSurvivesSteps seed maxSteps ↔ seedSurvivesSteps other maxSteps := by
  have hFive := seed_ge_five hSeed
  have hFiveOther := seed_ge_five hOther
  have hIff := hitsVineWithin_iff_of_mod_eq (maxSteps := maxSteps)
    (seed_odd hSeed) (by omega) (seed_odd hOther) (by omega) hMod
  have hT := seedTerminatesAtVineWithin_iff_hitsVineWithin (maxSteps := maxSteps) hSeed
  have hTOther := seedTerminatesAtVineWithin_iff_hitsVineWithin (maxSteps := maxSteps) hOther
  unfold seedSurvivesSteps
  constructor
  · rintro ⟨_, hNot⟩
    refine ⟨hOther, ?_⟩
    intro hTerm
    exact hNot (hT.mpr (hIff.mpr (hTOther.mp hTerm)))
  · rintro ⟨_, hNot⟩
    refine ⟨hSeed, ?_⟩
    intro hTerm
    exact hNot (hTOther.mpr (hIff.mp (hT.mp hTerm)))

/-! ### Modular form (modulo \`8 * 3 ^ (maxSteps + 1)\`) -/

/-- The limb modulus for a step budget: \`8 * 3 ^ (maxSteps + 1)\`. -/
def limbModulus (maxSteps : Nat) : Nat :=
  8 * 3 ^ (maxSteps + 1)

/-- The residue class \`residueClass\` modulo \`limbModulus maxSteps\` survives \`maxSteps\` steps
when it contains at least one blue seed that survives \`maxSteps\` steps. -/
def survivingResidueClass (maxSteps residueClass : Nat) : Prop :=
  ∃ seed : Nat, seedSurvivesSteps seed maxSteps ∧ seed % limbModulus maxSteps = residueClass

/-- \`leastRepresentative\` is the least blue seed in residue class \`residueClass\` modulo
\`modulus\`. -/
def isLeastBlueSeedRepresentative (modulus residueClass leastRepresentative : Nat) : Prop :=
  isSeed leastRepresentative ∧ leastRepresentative % modulus = residueClass ∧
    ∀ seed : Nat, isSeed seed → seed % modulus = residueClass → leastRepresentative ≤ seed

/-- Every residue class that contains a blue seed has a least blue seed representative. -/
theorem leastBlueSeedRepresentative_exists {modulus residueClass seed : Nat}
    (hSeed : isSeed seed) (hClass : seed % modulus = residueClass) :
    ∃ leastRepresentative, isLeastBlueSeedRepresentative modulus residueClass leastRepresentative := by
  induction seed using Nat.strongRecOn with
  | ind seed ih =>
    by_cases hSmaller : ∃ smaller, smaller < seed ∧ isSeed smaller ∧ smaller % modulus = residueClass
    · obtain ⟨smaller, hLt, hSmallerSeed, hSmallerClass⟩ := hSmaller
      exact ih smaller hLt hSmallerSeed hSmallerClass
    · refine ⟨seed, hSeed, hClass, ?_⟩
      intro other hOtherSeed hOtherClass
      apply Nat.le_of_not_lt
      intro hLt
      exact hSmaller ⟨other, hLt, hOtherSeed, hOtherClass⟩

/-- Agreeing modulo \`8 * 3 ^ (maxSteps + 1)\` implies agreeing modulo \`3 ^ (maxSteps + 1)\`. -/
theorem mod_three_pow_eq_of_limbModulus_eq {left right maxSteps : Nat}
    (hMod : left % limbModulus maxSteps = right % limbModulus maxSteps) :
    left % 3 ^ (maxSteps + 1) = right % 3 ^ (maxSteps + 1) := by
  have hDvd : 3 ^ (maxSteps + 1) ∣ limbModulus maxSteps := ⟨8, by unfold limbModulus; rw [Nat.mul_comm]⟩
  rw [← Nat.mod_mod_of_dvd left hDvd, ← Nat.mod_mod_of_dvd right hDvd, hMod]

/-- In a surviving residue class modulo \`8 * 3 ^ (maxSteps + 1)\`, the least blue seed
representative itself survives \`maxSteps\` steps. -/
theorem leastRepresentative_survives {maxSteps residueClass leastRepresentative : Nat}
    (hSurviving : survivingResidueClass maxSteps residueClass)
    (hLeast : isLeastBlueSeedRepresentative (limbModulus maxSteps) residueClass leastRepresentative) :
    seedSurvivesSteps leastRepresentative maxSteps := by
  obtain ⟨seed, hSurvives, hClass⟩ := hSurviving
  have hMod := mod_three_pow_eq_of_limbModulus_eq (hClass.trans hLeast.2.1.symm)
  exact (seedSurvivesSteps_iff_of_mod_eq hSurvives.1 hLeast.1 hMod).mp hSurvives

/-- Modular range-bounded coverage: for every range bound there is a step budget such that every
surviving residue class modulo \`8 * 3 ^ (maxSteps + 1)\` has its least blue seed representative
strictly above the range bound. -/
def modularRangeBoundedCoverage : Prop :=
  ∀ rangeBound : Nat, ∃ maxSteps : Nat, ∀ residueClass leastRepresentative : Nat,
    survivingResidueClass maxSteps residueClass →
    isLeastBlueSeedRepresentative (limbModulus maxSteps) residueClass leastRepresentative →
      leastRepresentative > rangeBound

/-- Modular range-bounded coverage implies the survivor form of range-bounded coverage. -/
theorem modularRangeBoundedCoverage_implies_rangeBoundedSurvival
    (hModular : modularRangeBoundedCoverage) : rangeBoundedSurvival := by
  intro rangeBound
  obtain ⟨maxSteps, hSteps⟩ := hModular rangeBound
  refine ⟨maxSteps, ?_⟩
  intro seed hSurvives
  obtain ⟨leastRepresentative, hLeast⟩ :=
    leastBlueSeedRepresentative_exists (modulus := limbModulus maxSteps)
      (residueClass := seed % limbModulus maxSteps) hSurvives.1 rfl
  have hSurvivingClass : survivingResidueClass maxSteps (seed % limbModulus maxSteps) :=
    ⟨seed, hSurvives, rfl⟩
  have hGt : leastRepresentative > rangeBound := hSteps _ _ hSurvivingClass hLeast
  have hLe : leastRepresentative ≤ seed := hLeast.2.2 seed hSurvives.1 rfl
  omega

/-- Conversely, the survivor form implies modular range-bounded coverage, because the least blue
seed representative of a surviving residue class survives as well. -/
theorem rangeBoundedSurvival_implies_modularRangeBoundedCoverage
    (hSurvival : rangeBoundedSurvival) : modularRangeBoundedCoverage := by
  intro rangeBound
  obtain ⟨maxSteps, hSteps⟩ := hSurvival rangeBound
  refine ⟨maxSteps, ?_⟩
  intro residueClass leastRepresentative hSurviving hLeast
  exact hSteps leastRepresentative (leastRepresentative_survives hSurviving hLeast)

/-- The modular form and the survivor form of range-bounded coverage are equivalent. -/
theorem modularRangeBoundedCoverage_iff_rangeBoundedSurvival :
    modularRangeBoundedCoverage ↔ rangeBoundedSurvival :=
  ⟨modularRangeBoundedCoverage_implies_rangeBoundedSurvival,
    rangeBoundedSurvival_implies_modularRangeBoundedCoverage⟩

/-- **Modular range-bounded coverage implies every blue seed terminates at a vine.**
If for every range bound there is a step budget such that every surviving residue class modulo
\`8 * 3 ^ (maxSteps + 1)\` has least blue seed representative above the range bound, then every
blue seed terminates at a vine in finitely many steps. (The hypothesis is assumed, not proved.) -/
theorem modular_range_bounded_coverage_implies_all_seeds_terminate
    (hModular : modularRangeBoundedCoverage) :
    ∀ seed : Nat, isSeed seed → seedTerminatesAtVine seed :=
  range_bounded_survival_implies_all_seeds_terminate
    (modularRangeBoundedCoverage_implies_rangeBoundedSurvival hModular)

end LeanStructural

