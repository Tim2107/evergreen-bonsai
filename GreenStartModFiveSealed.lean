import LimbWords

/-!
# GreenStartModFiveSealed: An elementary seal by remainders modulo five

If every red run has even length and the total number of green shoots leaves remainder 2
when divided by 4, no starting seed can walk the limb shape and be planted back onto itself
by its final bearer. The proof is pure arithmetic on natural numbers and uses no outside result.
-/

namespace LeanStructural

/-- A limb shape lists its runs in the order they are walked. -/
abbrev LimbShape := List RunBlock

/-- A green run of the given length. -/
def greenRun (greenCount : Nat) : RunBlock := ⟨SegmentStep.longStep, greenCount⟩

/-- A red run of the given length. -/
def redRun (redCount : Nat) : RunBlock := ⟨SegmentStep.shortStep, redCount⟩

/-- Planting the final bearer creates the seed `4 * bearer + 1`. -/
def planting (bearer : Nat) : Nat := 4 * bearer + 1

/-- Exact arithmetic walk. Each green shoot satisfies `3 * next = 4 * node - 1`,
and each red shoot satisfies `3 * next = 2 * node - 1`, written without subtraction. -/
inductive WalksTo : LimbWord → Nat → Nat → Prop where
  | stay (node : Nat) : WalksTo [] node node
  | greenShoot {rest : LimbWord} {node nextNode bearer : Nat} :
      3 * nextNode + 1 = 4 * node →
      WalksTo rest nextNode bearer →
      WalksTo (SegmentStep.longStep :: rest) node bearer
  | redShoot {rest : LimbWord} {node nextNode bearer : Nat} :
      3 * nextNode + 1 = 2 * node →
      WalksTo rest nextNode bearer →
      WalksTo (SegmentStep.shortStep :: rest) node bearer

/-- Number of green shoots in a limb word. -/
def limbGreenCount : LimbWord → Nat
  | [] => 0
  | SegmentStep.longStep :: rest => limbGreenCount rest + 1
  | SegmentStep.shortStep :: rest => limbGreenCount rest

/-- Total number of green shoots in a limb shape. -/
def shapeGreenCount : LimbShape → Nat
  | [] => 0
  | ⟨SegmentStep.longStep, greenCount⟩ :: rest => greenCount + shapeGreenCount rest
  | ⟨SegmentStep.shortStep, _⟩ :: rest => shapeGreenCount rest

/-- Every red run of the limb shape has even length. -/
def EveryRedRunEven (limbShape : LimbShape) : Prop :=
  ∀ run, run ∈ limbShape → run.stepKind = SegmentStep.shortStep → run.runLength % 2 = 0

/-- The opposite shoot colour. -/
def oppositeShoot : SegmentStep → SegmentStep
  | SegmentStep.longStep => SegmentStep.shortStep
  | SegmentStep.shortStep => SegmentStep.longStep

/-- Nonempty runs alternating in colour, beginning with the given colour. -/
inductive AlternatingRuns : SegmentStep → LimbShape → Prop where
  | empty (shoot : SegmentStep) : AlternatingRuns shoot []
  | next {shoot : SegmentStep} {runLength : Nat} {rest : LimbShape} :
      runLength ≥ 1 →
      AlternatingRuns (oppositeShoot shoot) rest →
      AlternatingRuns shoot (⟨shoot, runLength⟩ :: rest)

/-- A green-start limb shape: nonempty alternating runs, starting green and ending in either colour. -/
def GreenStartShape (limbShape : LimbShape) : Prop :=
  limbShape ≠ [] ∧ AlternatingRuns SegmentStep.longStep limbShape

/-- A sealed limb shape admits no walk from a starting seed to a bearer whose planting
creates that same starting seed. -/
def VineTipSealed (limbShape : LimbShape) : Prop :=
  ∀ startingSeed bearer, WalksTo (expandRunBlocks limbShape) startingSeed bearer →
    planting bearer ≠ startingSeed

/-! ## Single shoots and pairs modulo five -/

theorem greenShoot_modFive {node nextNode : Nat}
    (hGreen : 3 * nextNode + 1 = 4 * node) :
    nextNode % 5 = (3 * node + 3) % 5 := by
  omega

theorem redShoot_modFive {node nextNode : Nat}
    (hRed : 3 * nextNode + 1 = 2 * node) :
    nextNode % 5 = (4 * node + 3) % 5 := by
  omega

/-- Two consecutive red shoots preserve the remainder modulo five. -/
theorem redPair_preserves_modFive {node middleNode endNode : Nat}
    (hFirst : 3 * middleNode + 1 = 2 * node)
    (hSecond : 3 * endNode + 1 = 2 * middleNode) :
    endNode % 5 = node % 5 := by
  omega

/-- Two consecutive green shoots send the node to `4 * node + 2` modulo five. -/
theorem greenPair_modFive {node middleNode endNode : Nat}
    (hFirst : 3 * middleNode + 1 = 4 * node)
    (hSecond : 3 * endNode + 1 = 4 * middleNode) :
    endNode % 5 = (4 * node + 2) % 5 := by
  omega

/-- The remainder modulo five after a given number of green shoots, counted modulo four. -/
def greenRemainderModFive (greenCount node : Nat) : Nat :=
  if greenCount % 4 = 0 then node % 5
  else if greenCount % 4 = 1 then (3 * node + 3) % 5
  else if greenCount % 4 = 2 then (4 * node + 2) % 5
  else (2 * node + 4) % 5

theorem greenRemainderModFive_zero (node : Nat) :
    greenRemainderModFive 0 node = node % 5 := rfl

theorem greenRemainderModFive_two (greenCount node : Nat) (h : greenCount % 4 = 2) :
    greenRemainderModFive greenCount node = (4 * node + 2) % 5 := by
  simp [greenRemainderModFive, h]

theorem greenRemainderModFive_four {node firstNode secondNode thirdNode endNode : Nat}
    (hFirst : 3 * firstNode + 1 = 4 * node)
    (hSecond : 3 * secondNode + 1 = 4 * firstNode)
    (hThird : 3 * thirdNode + 1 = 4 * secondNode)
    (hFourth : 3 * endNode + 1 = 4 * thirdNode) :
    endNode % 5 = node % 5 := by
  omega

theorem greenRemainderModFive_same_remainder (greenCount : Nat) {node otherNode : Nat}
    (h : otherNode % 5 = node % 5) :
    greenRemainderModFive greenCount otherNode = greenRemainderModFive greenCount node := by
  unfold greenRemainderModFive
  split <;> (try split) <;> (try split) <;> omega

theorem greenRemainderModFive_succ_green (greenCount : Nat) {node nextNode : Nat}
    (hGreen : 3 * nextNode + 1 = 4 * node) :
    greenRemainderModFive greenCount nextNode =
      greenRemainderModFive (greenCount + 1) node := by
  have hCases : greenCount % 4 = 0 ∨ greenCount % 4 = 1 ∨
      greenCount % 4 = 2 ∨ greenCount % 4 = 3 := by omega
  rcases hCases with h | h | h | h <;>
  (have hNext : (greenCount + 1) % 4 = (greenCount % 4 + 1) % 4 := by omega
   simp only [greenRemainderModFive, hNext, h]
   simp
   omega)

/-! ## Combining walks -/

theorem WalksTo.split_append {first second : LimbWord} {node bearer : Nat}
    (hWalk : WalksTo (first ++ second) node bearer) :
    ∃ middleNode, WalksTo first node middleNode ∧ WalksTo second middleNode bearer := by
  induction first generalizing node with
  | nil => exact ⟨node, WalksTo.stay node, hWalk⟩
  | cons shoot rest ih =>
    cases shoot with
    | longStep =>
      cases hWalk with
      | greenShoot hGreen hRest =>
        obtain ⟨middleNode, hFirst, hSecond⟩ := ih hRest
        exact ⟨middleNode, WalksTo.greenShoot hGreen hFirst, hSecond⟩
    | shortStep =>
      cases hWalk with
      | redShoot hRed hRest =>
        obtain ⟨middleNode, hFirst, hSecond⟩ := ih hRest
        exact ⟨middleNode, WalksTo.redShoot hRed hFirst, hSecond⟩

theorem WalksTo.join_append {first second : LimbWord} {node middleNode bearer : Nat}
    (hFirst : WalksTo first node middleNode) (hSecond : WalksTo second middleNode bearer) :
    WalksTo (first ++ second) node bearer := by
  induction hFirst with
  | stay => exact hSecond
  | greenShoot hGreen _ ih => exact WalksTo.greenShoot hGreen (ih hSecond)
  | redShoot hRed _ ih => exact WalksTo.redShoot hRed (ih hSecond)

/-! ## Runs -/

/-- An even red run preserves the remainder modulo five. -/
theorem evenRedRun_preserves_modFive :
    ∀ (redCount node bearer : Nat), redCount % 2 = 0 →
      WalksTo (List.replicate redCount SegmentStep.shortStep) node bearer →
      bearer % 5 = node % 5 := by
  intro redCount
  induction redCount using Nat.strongRecOn with
  | ind redCount ih =>
    intro node bearer hEven hWalk
    match redCount, ih, hEven, hWalk with
    | 0, _, _, hWalk =>
      cases hWalk
      rfl
    | 1, _, hEven, _ => omega
    | smaller + 2, ih, hEven, hWalk =>
      cases hWalk with
      | redShoot hFirst hRest =>
        cases hRest with
        | redShoot hSecond hTail =>
          have hPair := redPair_preserves_modFive hFirst hSecond
          have hTailRemainder := ih smaller (by omega) _ bearer (by omega) hTail
          omega

/-- A green run sends the node to the remainder determined by the length of the run. -/
theorem greenRun_modFive :
    ∀ (greenCount node bearer : Nat),
      WalksTo (List.replicate greenCount SegmentStep.longStep) node bearer →
      bearer % 5 = greenRemainderModFive greenCount node := by
  intro greenCount
  induction greenCount with
  | zero =>
    intro node bearer hWalk
    cases hWalk
    rfl
  | succ greenCount ih =>
    intro node bearer hWalk
    cases hWalk with
    | greenShoot hGreen hRest =>
      rw [ih _ bearer hRest]
      exact greenRemainderModFive_succ_green greenCount hGreen

theorem limbGreenCount_append (first second : LimbWord) :
    limbGreenCount (first ++ second) = limbGreenCount first + limbGreenCount second := by
  induction first with
  | nil => simp [limbGreenCount]
  | cons shoot rest ih =>
    cases shoot <;> simp [limbGreenCount, ih] <;> omega

theorem limbGreenCount_greenRun (greenCount : Nat) :
    limbGreenCount (List.replicate greenCount SegmentStep.longStep) = greenCount := by
  induction greenCount with
  | zero => rfl
  | succ greenCount ih => simp [List.replicate_succ, limbGreenCount, ih]

theorem limbGreenCount_redRun (redCount : Nat) :
    limbGreenCount (List.replicate redCount SegmentStep.shortStep) = 0 := by
  induction redCount with
  | zero => rfl
  | succ redCount ih => simp [List.replicate_succ, limbGreenCount, ih]

theorem limbGreenCount_expandRunBlocks (limbShape : LimbShape) :
    limbGreenCount (expandRunBlocks limbShape) = shapeGreenCount limbShape := by
  induction limbShape with
  | nil => rfl
  | cons run rest ih =>
    obtain ⟨shoot, runLength⟩ := run
    cases shoot <;>
      simp [expandRunBlocks, limbGreenCount_append, shapeGreenCount,
        limbGreenCount_greenRun, limbGreenCount_redRun, ih]


/-- A compatible first green remainder advances the green count by one. -/
theorem greenRemainderModFive_succ_congr (greenCount : Nat) {node nextNode : Nat}
    (hGreen : nextNode % 5 = (3 * node + 3) % 5) :
    greenRemainderModFive greenCount nextNode =
      greenRemainderModFive (greenCount + 1) node := by
  have hCases : greenCount % 4 = 0 ∨ greenCount % 4 = 1 ∨
      greenCount % 4 = 2 ∨ greenCount % 4 = 3 := by omega
  rcases hCases with h | h | h | h <;>
  (have hNext : (greenCount + 1) % 4 = (greenCount % 4 + 1) % 4 := by omega
   simp only [greenRemainderModFive, hNext, h]
   simp
   omega)

/-- Green counts add when green remainders are composed. -/
theorem greenRemainderModFive_add :
    ∀ (firstCount secondCount node middleNode : Nat),
      middleNode % 5 = greenRemainderModFive firstCount node →
      greenRemainderModFive secondCount middleNode =
        greenRemainderModFive (firstCount + secondCount) node := by
  intro firstCount
  induction firstCount with
  | zero =>
    intro secondCount node middleNode h
    simp only [greenRemainderModFive_zero] at h
    simp only [Nat.zero_add]
    exact greenRemainderModFive_same_remainder secondCount h
  | succ firstCount ih =>
    intro secondCount node middleNode h
    let firstGreen := (3 * node + 3) % 5
    have hFirst : firstGreen % 5 = (3 * node + 3) % 5 := Nat.mod_mod _ _
    have hMiddle : middleNode % 5 = greenRemainderModFive firstCount firstGreen := by
      rw [greenRemainderModFive_succ_congr firstCount hFirst]
      exact h
    have hResult := ih secondCount firstGreen middleNode hMiddle
    rw [greenRemainderModFive_succ_congr (firstCount + secondCount) hFirst] at hResult
    have hSum : firstCount + 1 + secondCount = firstCount + secondCount + 1 := by omega
    rw [hSum]
    exact hResult

/-- When every red run is even, the bearer's remainder modulo five depends only on the
starting seed and the total green count modulo four. -/
theorem evenRedShape_bearer_modFive (limbShape : LimbShape) :
    EveryRedRunEven limbShape →
    ∀ startingSeed bearer,
      WalksTo (expandRunBlocks limbShape) startingSeed bearer →
      bearer % 5 = greenRemainderModFive (shapeGreenCount limbShape) startingSeed := by
  induction limbShape with
  | nil =>
    intro _ startingSeed bearer hWalk
    change WalksTo [] startingSeed bearer at hWalk
    cases hWalk
    rfl
  | cons run rest ih =>
    intro hEven startingSeed bearer hWalk
    have hRestEven : EveryRedRunEven rest := by
      intro laterRun hMember
      exact hEven laterRun (List.mem_cons_of_mem run hMember)
    change WalksTo (List.replicate run.runLength run.stepKind ++ expandRunBlocks rest)
      startingSeed bearer at hWalk
    obtain ⟨middleNode, hRun, hRest⟩ := hWalk.split_append
    have hBearer := ih hRestEven middleNode bearer hRest
    obtain ⟨shoot, runLength⟩ := run
    cases shoot with
    | longStep =>
      exact hBearer.trans
        (greenRemainderModFive_add runLength (shapeGreenCount rest) startingSeed middleNode
          (greenRun_modFive runLength startingSeed middleNode hRun))
    | shortStep =>
      have hRedEven : runLength % 2 = 0 := hEven _ List.mem_cons_self rfl
      have hRed := evenRedRun_preserves_modFive runLength startingSeed middleNode hRedEven hRun
      exact hBearer.trans (greenRemainderModFive_same_remainder _ hRed)

/-- Reversing planting: if the planted bearer is the starting seed, the bearer is
`4 * startingSeed + 1` modulo five. -/
theorem planting_reverse_modFive {startingSeed bearer : Nat}
    (hPlant : planting bearer = startingSeed) :
    bearer % 5 = (4 * startingSeed + 1) % 5 := by
  unfold planting at hPlant
  omega

/-- The two-green remainder can never be the bearer required by planting. -/
theorem twoGreen_incompatible_with_planting {startingSeed bearer : Nat}
    (hBearer : bearer % 5 = (4 * startingSeed + 2) % 5) :
    planting bearer ≠ startingSeed := by
  intro hPlant
  have hReverse := planting_reverse_modFive hPlant
  omega

/-- Main theorem: if every red run is even and the total green count leaves remainder 2
modulo 4, the limb shape is sealed at the vine-tip. No bound on the number of segments is needed. -/
theorem greenStart_modFive_family_sealed (limbShape : LimbShape)
    (hRedEven : EveryRedRunEven limbShape)
    (hGreenCount : shapeGreenCount limbShape % 4 = 2) :
    VineTipSealed limbShape := by
  intro startingSeed bearer hWalk
  apply twoGreen_incompatible_with_planting
  rw [evenRedShape_bearer_modFive limbShape hRedEven startingSeed bearer hWalk]
  exact greenRemainderModFive_two _ _ hGreenCount

/-- Explicit form for green-start alternating limb shapes of every segment count. -/
theorem greenStart_modFive_no_selfGrafting (limbShape : LimbShape)
    (_hShape : GreenStartShape limbShape)
    (hRedEven : EveryRedRunEven limbShape)
    (hGreenCount : shapeGreenCount limbShape % 4 = 2) :
    ¬ ∃ startingSeed bearer,
      WalksTo (expandRunBlocks limbShape) startingSeed bearer ∧
      4 * bearer + 1 = startingSeed := by
  rintro ⟨startingSeed, bearer, hWalk, hPlant⟩
  exact greenStart_modFive_family_sealed limbShape hRedEven hGreenCount
    startingSeed bearer hWalk hPlant

/-! ## Connection with the existing checked shoots -/

theorem followWord_implies_walksTo {word : LimbWord} {node bearer : Nat}
    (hFollow : followWord word node = some bearer) :
    WalksTo word node bearer := by
  induction word generalizing node with
  | nil =>
    simp only [followWord, Option.some.injEq] at hFollow
    subst hFollow
    exact WalksTo.stay _
  | cons shoot rest ih =>
    simp only [followWord] at hFollow
    cases hStep : applyStep shoot node with
    | none => simp [hStep] at hFollow
    | some nextNode =>
      simp only [hStep, Option.bind_some] at hFollow
      have hExact := applyStep_exact_equation hStep
      cases shoot with
      | longStep => exact WalksTo.greenShoot (by simpa [doublingCost] using hExact) (ih hFollow)
      | shortStep => exact WalksTo.redShoot (by simpa [doublingCost] using hExact) (ih hFollow)

/-- The existing checked limb walk is likewise sealed. -/
theorem greenStart_modFive_followWord_sealed (limbShape : LimbShape)
    (hRedEven : EveryRedRunEven limbShape)
    (hGreenCount : shapeGreenCount limbShape % 4 = 2)
    (startingSeed bearer : Nat)
    (hFollow : followWord (expandRunBlocks limbShape) startingSeed = some bearer) :
    sprout bearer ≠ startingSeed :=
  greenStart_modFive_family_sealed limbShape hRedEven hGreenCount startingSeed bearer
    (followWord_implies_walksTo hFollow)

/-- Existing self-grafting at the final vine node is impossible for this family. -/
theorem greenStart_modFive_finalVine_not_selfGrafting (limbShape : LimbShape)
    (hRedEven : EveryRedRunEven limbShape)
    (hGreenCount : shapeGreenCount limbShape % 4 = 2)
    (startingSeed : Nat) :
    ¬ selfGrafting (expandRunBlocks limbShape) startingSeed
      (expandRunBlocks limbShape).length := by
  rintro ⟨_, _, bearer, hBearer, hSprout⟩
  unfold nodeAtStep at hBearer
  rw [List.take_length] at hBearer
  exact greenStart_modFive_followWord_sealed limbShape hRedEven hGreenCount
    startingSeed bearer hBearer hSprout

/-! ## Concrete limb shapes -/

/-- G₂R₂ is sealed at the vine-tip. -/
theorem greenTwo_redTwo_sealed : VineTipSealed [greenRun 2, redRun 2] := by
  apply greenStart_modFive_family_sealed
  · intro run hMember
    simp only [List.mem_cons, or_false, List.not_mem_nil] at hMember
    rcases hMember with rfl | rfl <;> decide
  · decide

/-- G₄R₂G₂ is sealed at the vine-tip. -/
theorem greenFour_redTwo_greenTwo_sealed :
    VineTipSealed [greenRun 4, redRun 2, greenRun 2] := by
  apply greenStart_modFive_family_sealed
  · intro run hMember
    simp only [List.mem_cons, or_false, List.not_mem_nil] at hMember
    rcases hMember with rfl | rfl | rfl <;> decide
  · decide

/-- G₃R₄G₂R₆G₅ is sealed at the vine-tip. -/
theorem greenThree_redFour_greenTwo_redSix_greenFive_sealed :
    VineTipSealed [greenRun 3, redRun 4, greenRun 2, redRun 6, greenRun 5] := by
  apply greenStart_modFive_family_sealed
  · intro run hMember
    simp only [List.mem_cons, or_false, List.not_mem_nil] at hMember
    rcases hMember with rfl | rfl | rfl | rfl | rfl <;> decide
  · decide

/-! ## General remainder criterion for any divisor -/

/-- Two natural numbers leave the same remainder after division by the given divisor. -/
def SameRemainder (divisor first second : Nat) : Prop :=
  first % divisor = second % divisor

theorem SameRemainder.refl (divisor node : Nat) : SameRemainder divisor node node := rfl

theorem SameRemainder.trans {divisor first second third : Nat}
    (hFirst : SameRemainder divisor first second)
    (hSecond : SameRemainder divisor second third) :
    SameRemainder divisor first third := Eq.trans hFirst hSecond

theorem SameRemainder.symm {divisor first second : Nat}
    (h : SameRemainder divisor first second) : SameRemainder divisor second first := Eq.symm h

theorem SameRemainder.add {divisor first second otherFirst otherSecond : Nat}
    (hFirst : SameRemainder divisor first second)
    (hSecond : SameRemainder divisor otherFirst otherSecond) :
    SameRemainder divisor (first + otherFirst) (second + otherSecond) := by
  unfold SameRemainder at *
  rw [Nat.add_mod first, Nat.add_mod second, hFirst, hSecond]

theorem SameRemainder.mul {divisor first second otherFirst otherSecond : Nat}
    (hFirst : SameRemainder divisor first second)
    (hSecond : SameRemainder divisor otherFirst otherSecond) :
    SameRemainder divisor (first * otherFirst) (second * otherSecond) := by
  unfold SameRemainder at *
  rw [Nat.mul_mod first, Nat.mul_mod second, hFirst, hSecond]

theorem SameRemainder.reduce (divisor node : Nat) :
    SameRemainder divisor (node % divisor) node := Nat.mod_mod _ _

theorem SameRemainder.reduceNode (divisor node : Nat) :
    SameRemainder divisor node (node % divisor) := (Nat.mod_mod _ _).symm

/-- A composed bearer map: the bearer leaves the same remainder as
`multiplier * startingSeed + offset`. -/
structure BearerRemainderMap where
  multiplier : Nat
  offset : Nat
  deriving DecidableEq, Repr

/-- Evaluate a bearer remainder map. -/
def BearerRemainderMap.evaluate (bearerMap : BearerRemainderMap) (startingSeed : Nat) : Nat :=
  bearerMap.multiplier * startingSeed + bearerMap.offset

/-- Compose the affine remainder maps of all shoots, using an inverse of three for the divisor.
In place of subtracting one, this adds `divisor - 1`. -/
def composeBearerRemainderMap (divisor inverseOfThree : Nat) : LimbWord → BearerRemainderMap
  | [] => ⟨1, 0⟩
  | shoot :: rest =>
    let later := composeBearerRemainderMap divisor inverseOfThree rest
    ⟨(later.multiplier * (inverseOfThree * 2 ^ doublingCost shoot)) % divisor,
     (later.multiplier * (inverseOfThree * (divisor - 1)) + later.offset) % divisor⟩

theorem shoot_affine_remainder {divisor inverseOfThree node nextNode factor : Nat}
    (hDivisor : divisor ≥ 1)
    (hInverse : SameRemainder divisor (3 * inverseOfThree) 1)
    (hShoot : 3 * nextNode + 1 = factor * node) :
    SameRemainder divisor nextNode
      ((inverseOfThree * factor) * node + inverseOfThree * (divisor - 1)) := by
  have hIdentity :
      (inverseOfThree * factor) * node + inverseOfThree * (divisor - 1) =
        (3 * inverseOfThree) * nextNode + inverseOfThree * divisor := by
    calc
      (inverseOfThree * factor) * node + inverseOfThree * (divisor - 1)
          = inverseOfThree * (factor * node) + inverseOfThree * (divisor - 1) := by
            rw [Nat.mul_assoc]
      _ = inverseOfThree * (3 * nextNode + 1) + inverseOfThree * (divisor - 1) := by
            rw [hShoot]
      _ = (3 * inverseOfThree) * nextNode +
            inverseOfThree * (1 + (divisor - 1)) := by
            simp [Nat.mul_add, Nat.add_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ = (3 * inverseOfThree) * nextNode + inverseOfThree * divisor := by
            congr 2
            omega
  rw [hIdentity]
  have hFirst := SameRemainder.mul hInverse (SameRemainder.refl divisor nextNode)
  have hZero : SameRemainder divisor (inverseOfThree * divisor) 0 := by
    unfold SameRemainder
    simp
  have hBoth := SameRemainder.add hFirst hZero
  simpa [SameRemainder, eq_comm] using hBoth

theorem composeRemainderStep {divisor inverseOfThree node nextNode bearer : Nat}
    {shoot : SegmentStep} {rest : LimbWord}
    (hStep : SameRemainder divisor nextNode
      ((inverseOfThree * 2 ^ doublingCost shoot) * node + inverseOfThree * (divisor - 1)))
    (hLater : bearer % divisor =
      (composeBearerRemainderMap divisor inverseOfThree rest).evaluate nextNode % divisor) :
    bearer % divisor =
      (composeBearerRemainderMap divisor inverseOfThree (shoot :: rest)).evaluate node % divisor := by
  let later := composeBearerRemainderMap divisor inverseOfThree rest
  let factor := inverseOfThree * 2 ^ doublingCost shoot
  let negative := inverseOfThree * (divisor - 1)
  have hSubstituted :
      SameRemainder divisor bearer
        (later.multiplier * (factor * node + negative) + later.offset) :=
    SameRemainder.trans hLater
      (SameRemainder.add
        (SameRemainder.mul (SameRemainder.refl _ _) hStep)
        (SameRemainder.refl _ _))
  have hExpanded :
      later.multiplier * (factor * node + negative) + later.offset =
        (later.multiplier * factor) * node + (later.multiplier * negative + later.offset) := by
    simp [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
  rw [hExpanded] at hSubstituted
  apply SameRemainder.trans hSubstituted
  change SameRemainder divisor _
    (((later.multiplier * factor) % divisor) * node +
      (later.multiplier * negative + later.offset) % divisor)
  exact SameRemainder.add
    (SameRemainder.mul (SameRemainder.reduceNode _ _) (SameRemainder.refl _ _))
    (SameRemainder.reduceNode _ _)

/-- The composed affine map describes every exact walk modulo the divisor. -/
theorem composeBearerRemainderMap_correct {divisor inverseOfThree : Nat}
    (hDivisor : divisor ≥ 1)
    (hInverse : (3 * inverseOfThree) % divisor = 1 % divisor)
    {word : LimbWord} {startingSeed bearer : Nat}
    (hWalk : WalksTo word startingSeed bearer) :
    bearer % divisor =
      (composeBearerRemainderMap divisor inverseOfThree word).evaluate startingSeed % divisor := by
  induction hWalk with
  | stay node =>
    simp [composeBearerRemainderMap, BearerRemainderMap.evaluate]
  | @greenShoot rest node nextNode bearer hGreen _ ih =>
    have hStep : SameRemainder divisor nextNode
        ((inverseOfThree * 2 ^ doublingCost SegmentStep.longStep) * node +
          inverseOfThree * (divisor - 1)) :=
      shoot_affine_remainder hDivisor hInverse hGreen
    apply composeRemainderStep hStep ih
  | @redShoot rest node nextNode bearer hRed _ ih =>
    have hStep : SameRemainder divisor nextNode
        ((inverseOfThree * 2 ^ doublingCost SegmentStep.shortStep) * node +
          inverseOfThree * (divisor - 1)) :=
      shoot_affine_remainder hDivisor hInverse hRed
    apply composeRemainderStep hStep ih


/-- General sealing criterion: choose any divisor for which three has an inverse.
If the composed affine bearer map is incompatible with planting for every remainder,
the limb shape is sealed. The divisor need not be prime. -/
theorem sealed_of_remainderMap_incompatible (limbShape : LimbShape)
    (divisor inverseOfThree : Nat)
    (hDivisor : divisor ≥ 1)
    (hInverse : (3 * inverseOfThree) % divisor = 1 % divisor)
    (hIncompatible : ∀ remainder, remainder < divisor →
      planting ((composeBearerRemainderMap divisor inverseOfThree
        (expandRunBlocks limbShape)).evaluate remainder) % divisor ≠ remainder) :
    VineTipSealed limbShape := by
  intro startingSeed bearer hWalk hPlant
  have hBearer := composeBearerRemainderMap_correct hDivisor hInverse hWalk
  let bearerMap := composeBearerRemainderMap divisor inverseOfThree (expandRunBlocks limbShape)
  have hReduce : SameRemainder divisor (bearerMap.evaluate startingSeed)
      (bearerMap.evaluate (startingSeed % divisor)) :=
    SameRemainder.add
      (SameRemainder.mul (SameRemainder.refl _ _) (SameRemainder.reduceNode _ _))
      (SameRemainder.refl _ _)
  have hCombined : SameRemainder divisor bearer
      (bearerMap.evaluate (startingSeed % divisor)) :=
    SameRemainder.trans hBearer hReduce
  have hPlanted : SameRemainder divisor (planting bearer)
      (planting (bearerMap.evaluate (startingSeed % divisor))) :=
    SameRemainder.add
      (SameRemainder.mul (SameRemainder.refl _ _) hCombined)
      (SameRemainder.refl _ _)
  apply hIncompatible (startingSeed % divisor) (Nat.mod_lt _ (by omega))
  change planting (bearerMap.evaluate (startingSeed % divisor)) % divisor = _
  rw [← hPlanted, hPlant]

#print axioms LeanStructural.greenShoot_modFive
#print axioms LeanStructural.redShoot_modFive
#print axioms LeanStructural.redPair_preserves_modFive
#print axioms LeanStructural.greenPair_modFive
#print axioms LeanStructural.greenRemainderModFive_zero
#print axioms LeanStructural.greenRemainderModFive_two
#print axioms LeanStructural.greenRemainderModFive_four
#print axioms LeanStructural.greenRemainderModFive_same_remainder
#print axioms LeanStructural.greenRemainderModFive_succ_green
#print axioms LeanStructural.WalksTo.split_append
#print axioms LeanStructural.WalksTo.join_append
#print axioms LeanStructural.evenRedRun_preserves_modFive
#print axioms LeanStructural.greenRun_modFive
#print axioms LeanStructural.limbGreenCount_append
#print axioms LeanStructural.limbGreenCount_greenRun
#print axioms LeanStructural.limbGreenCount_redRun
#print axioms LeanStructural.limbGreenCount_expandRunBlocks
#print axioms LeanStructural.greenRemainderModFive_succ_congr
#print axioms LeanStructural.greenRemainderModFive_add
#print axioms LeanStructural.evenRedShape_bearer_modFive
#print axioms LeanStructural.planting_reverse_modFive
#print axioms LeanStructural.twoGreen_incompatible_with_planting
#print axioms LeanStructural.greenStart_modFive_family_sealed
#print axioms LeanStructural.greenStart_modFive_no_selfGrafting
#print axioms LeanStructural.followWord_implies_walksTo
#print axioms LeanStructural.greenStart_modFive_followWord_sealed
#print axioms LeanStructural.greenStart_modFive_finalVine_not_selfGrafting
#print axioms LeanStructural.greenTwo_redTwo_sealed
#print axioms LeanStructural.greenFour_redTwo_greenTwo_sealed
#print axioms LeanStructural.greenThree_redFour_greenTwo_redSix_greenFive_sealed
#print axioms LeanStructural.SameRemainder.refl
#print axioms LeanStructural.SameRemainder.trans
#print axioms LeanStructural.SameRemainder.symm
#print axioms LeanStructural.SameRemainder.add
#print axioms LeanStructural.SameRemainder.mul
#print axioms LeanStructural.SameRemainder.reduce
#print axioms LeanStructural.SameRemainder.reduceNode
#print axioms LeanStructural.shoot_affine_remainder
#print axioms LeanStructural.composeRemainderStep
#print axioms LeanStructural.composeBearerRemainderMap_correct
#print axioms LeanStructural.sealed_of_remainderMap_incompatible

end LeanStructural
