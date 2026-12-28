/-!
# Branching: Short Shoots, Long Shoots, Seeds, Sprouts, and Odd-Node Classification

Pure `Nat` formalization aligned to Goldie's botanical glossary on positive odd numbers:
- **Seed** (`E₀ ≡ 5 mod 8`): blue entry point where a limb starts.
- **Sprout** (`4 * bearer + 1`): blue seed produced by a bearer's whorl jump.
- **Short shoot** (spur, `R`): 1-doubling first child `n ↦ (2 * n - 1) / 3` for odd `n ≡ 2 (mod 3)`,
  always landing on a red node (`r ≡ 3 (mod 4)`).
- **Long shoot** (runner, `G`): 2-doubling first child `n ↦ (4 * n - 1) / 3` for odd `n ≡ 1 (mod 3)`
  with `n ≥ 5`, always landing on a green node (`g ≡ 1 (mod 8)`, `g ≥ 9`).
- **Vine** (`V`): odd multiple of 3 (`3 ∣ n`), has no first child, terminates a limb.
-/

namespace LeanStructural

/-- A natural number is odd. -/
def isOdd (node : Nat) : Prop :=
  node % 2 = 1

/-- Red node (short shoot / spur column): odd number congruent to 3 mod 4. -/
def isRedNode (node : Nat) : Prop :=
  node % 4 = 3

/-- Green node (long shoot / runner column): odd number congruent to 1 mod 8. -/
def isGreenNode (node : Nat) : Prop :=
  node % 8 = 1

/-- Blue seed (`E₀`): odd number congruent to 5 mod 8. -/
def isSeed (node : Nat) : Prop :=
  node % 8 = 5

/-- Positive entry residue class `4 * t + 1` with `t ≥ 1` (`node ≥ 5`). -/
def isEntryClass (node : Nat) : Prop :=
  node % 4 = 1 ∧ node ≥ 5

/-- Vine (`V`): odd multiple of 3, which has no forward first-child leader and terminates a limb. -/
def isVine (node : Nat) : Prop :=
  node % 2 = 1 ∧ node % 3 = 0

/-- Valid source for a short shoot (1-doubling first child / spur). -/
def isShortShootSource (node : Nat) : Prop :=
  node % 2 = 1 ∧ node % 3 = 2

/-- Valid source for a long shoot (2-doubling first child / runner), excluding the trunk `1`. -/
def isLongShootSource (node : Nat) : Prop :=
  node % 2 = 1 ∧ node % 3 = 1 ∧ node ≥ 5

/-- Whorl sprout of a bearer: `4 * bearer + 1`. -/
def sprout (bearer : Nat) : Nat :=
  4 * bearer + 1

/-- Raw arithmetic formula for the short shoot (1-doubling first child / spur). -/
def shortShootRaw (node : Nat) : Nat :=
  (2 * node - 1) / 3

/-- Checked short shoot step on `Nat`. -/
def shortShoot (node : Nat) : Option Nat :=
  if node % 2 = 1 ∧ node % 3 = 2 then
    some (shortShootRaw node)
  else
    none

/-- Raw inverse of the short shoot: parent of a red node. -/
def shortShootParentRaw (redNode : Nat) : Nat :=
  (3 * redNode + 1) / 2

/-- Checked inverse of the short shoot on `Nat`. -/
def shortShootParent (redNode : Nat) : Option Nat :=
  if redNode % 4 = 3 then
    some (shortShootParentRaw redNode)
  else
    none

/-- Raw arithmetic formula for the long shoot (2-doubling first child / runner). -/
def longShootRaw (node : Nat) : Nat :=
  (4 * node - 1) / 3

/-- Checked long shoot step on `Nat`. -/
def longShoot (node : Nat) : Option Nat :=
  if node % 2 = 1 ∧ node % 3 = 1 ∧ node ≥ 5 then
    some (longShootRaw node)
  else
    none

/-- Raw inverse of the long shoot: parent of a green node `g ≥ 9`. -/
def longShootParentRaw (greenNode : Nat) : Nat :=
  (3 * greenNode + 1) / 4

/-- Checked inverse of the long shoot on `Nat`. -/
def longShootParent (greenNode : Nat) : Option Nat :=
  if greenNode % 8 = 1 ∧ greenNode ≥ 9 then
    some (longShootParentRaw greenNode)
  else
    none

/-- The two shoot (leader / tip) colors in the branching structure. -/
inductive ShootColor where
  | shortShoot
  | longShoot
  deriving DecidableEq, Repr

/-- Exhaustive structural role of any positive odd natural number. -/
inductive OddNodeRole where
  | trunkOne
  | vine
  | shortShootSource
  | longShootSource
  deriving DecidableEq, Repr

/-- Classify a natural number into its branching role. -/
def classifyOddRole (node : Nat) : OddNodeRole :=
  if node = 1 then
    OddNodeRole.trunkOne
  else if node % 3 = 0 then
    OddNodeRole.vine
  else if node % 3 = 2 then
    OddNodeRole.shortShootSource
  else
    OddNodeRole.longShootSource

theorem redNode_isOdd {node : Nat} (h : isRedNode node) : isOdd node := by
  unfold isRedNode at h
  unfold isOdd
  omega

theorem greenNode_isOdd {node : Nat} (h : isGreenNode node) : isOdd node := by
  unfold isGreenNode at h
  unfold isOdd
  omega

theorem seed_isOdd {node : Nat} (h : isSeed node) : isOdd node := by
  unfold isSeed at h
  unfold isOdd
  omega

theorem seed_isEntryClass {node : Nat} (h : isSeed node) : isEntryClass node := by
  unfold isSeed at h
  unfold isEntryClass
  omega

/-- Every odd bearer's sprout `4 * bearer + 1` is a blue seed (`5 mod 8`, `≥ 5`). -/
theorem sprout_isSeed {bearer : Nat} (hOdd : isOdd bearer) :
    isSeed (sprout bearer) ∧ sprout bearer ≥ 5 := by
  unfold isOdd at hOdd
  unfold isSeed sprout
  omega

theorem shortShootRaw_eq_exact {node : Nat} (h : isShortShootSource node) :
    3 * shortShootRaw node + 1 = 2 * node := by
  unfold isShortShootSource at h
  unfold shortShootRaw
  omega

theorem shortShootRaw_isRedNode {node : Nat} (h : isShortShootSource node) :
    isRedNode (shortShootRaw node) := by
  unfold isShortShootSource at h
  unfold isRedNode shortShootRaw
  omega

theorem shortShootParentRaw_isSource {redNode : Nat} (h : isRedNode redNode) :
    isShortShootSource (shortShootParentRaw redNode) := by
  unfold isRedNode at h
  unfold isShortShootSource shortShootParentRaw
  omega

theorem shortShoot_parent_roundtrip {node : Nat} (h : isShortShootSource node) :
    shortShootParentRaw (shortShootRaw node) = node := by
  unfold isShortShootSource at h
  unfold shortShootParentRaw shortShootRaw
  omega

theorem parent_shortShoot_roundtrip {redNode : Nat} (h : isRedNode redNode) :
    shortShootRaw (shortShootParentRaw redNode) = redNode := by
  unfold isRedNode at h
  unfold shortShootRaw shortShootParentRaw
  omega

theorem shortShoot_some_iff {node target : Nat} :
    shortShoot node = some target ↔ isShortShootSource node ∧ target = shortShootRaw node := by
  unfold shortShoot isShortShootSource
  by_cases h : node % 2 = 1 ∧ node % 3 = 2
  · simp [h, eq_comm]
  · simp [h]

theorem shortShootParent_some_iff {redNode parent : Nat} :
    shortShootParent redNode = some parent ↔ isRedNode redNode ∧ parent = shortShootParentRaw redNode := by
  unfold shortShootParent isRedNode
  by_cases h : redNode % 4 = 3
  · simp [h, eq_comm]
  · simp [h]

theorem shortShoot_option_roundtrip {node : Nat} (h : isShortShootSource node) :
    (shortShoot node).bind shortShootParent = some node := by
  have h1 : shortShoot node = some (shortShootRaw node) :=
    shortShoot_some_iff.mpr ⟨h, rfl⟩
  have hRed : isRedNode (shortShootRaw node) := shortShootRaw_isRedNode h
  have h2 : shortShootParent (shortShootRaw node) = some (shortShootParentRaw (shortShootRaw node)) :=
    shortShootParent_some_iff.mpr ⟨hRed, rfl⟩
  rw [h1]
  simp only [Option.bind_some, h2, shortShoot_parent_roundtrip h]

theorem longShootRaw_eq_exact {node : Nat} (h : isLongShootSource node) :
    3 * longShootRaw node + 1 = 4 * node := by
  unfold isLongShootSource at h
  unfold longShootRaw
  omega

theorem longShootRaw_isGreenNode {node : Nat} (h : isLongShootSource node) :
    isGreenNode (longShootRaw node) ∧ longShootRaw node ≥ 9 := by
  unfold isLongShootSource at h
  unfold isGreenNode longShootRaw
  omega

theorem longShootParentRaw_isSource {greenNode : Nat} (hGreen : isGreenNode greenNode) (hGe : greenNode ≥ 9) :
    isLongShootSource (longShootParentRaw greenNode) := by
  unfold isGreenNode at hGreen
  unfold isLongShootSource longShootParentRaw
  omega

theorem longShoot_parent_roundtrip {node : Nat} (h : isLongShootSource node) :
    longShootParentRaw (longShootRaw node) = node := by
  unfold isLongShootSource at h
  unfold longShootParentRaw longShootRaw
  omega

theorem parent_longShoot_roundtrip {greenNode : Nat} (hGreen : isGreenNode greenNode) (_hGe : greenNode ≥ 9) :
    longShootRaw (longShootParentRaw greenNode) = greenNode := by
  unfold isGreenNode at hGreen
  unfold longShootRaw longShootParentRaw
  omega

theorem longShoot_some_iff {node target : Nat} :
    longShoot node = some target ↔ isLongShootSource node ∧ target = longShootRaw node := by
  unfold longShoot isLongShootSource
  by_cases h : node % 2 = 1 ∧ node % 3 = 1 ∧ node ≥ 5
  · simp [h, eq_comm]
  · simp [h]

theorem longShootParent_some_iff {greenNode parent : Nat} :
    longShootParent greenNode = some parent ↔
      isGreenNode greenNode ∧ greenNode ≥ 9 ∧ parent = longShootParentRaw greenNode := by
  unfold longShootParent isGreenNode
  by_cases h : greenNode % 8 = 1 ∧ greenNode ≥ 9
  · simp [h, eq_comm]
  · simp [h]
    omega

theorem longShoot_option_roundtrip {node : Nat} (h : isLongShootSource node) :
    (longShoot node).bind longShootParent = some node := by
  have h1 : longShoot node = some (longShootRaw node) :=
    longShoot_some_iff.mpr ⟨h, rfl⟩
  have hGreen := longShootRaw_isGreenNode h
  have h2 : longShootParent (longShootRaw node) = some (longShootParentRaw (longShootRaw node)) :=
    longShootParent_some_iff.mpr ⟨hGreen.1, hGreen.2, rfl⟩
  rw [h1]
  simp only [Option.bind_some, h2, longShoot_parent_roundtrip h]

/-- Exhaustive classification of positive odd natural numbers. -/
theorem odd_node_classification {node : Nat} (hOdd : isOdd node) :
    node = 1 ∨ isVine node ∨ isShortShootSource node ∨ isLongShootSource node := by
  unfold isOdd at hOdd
  unfold isVine isShortShootSource isLongShootSource
  omega

/-- The classification role matches the exact predicate for every positive odd number. -/
theorem classifyOddRole_sound {node : Nat} (hOdd : isOdd node) :
    match classifyOddRole node with
    | OddNodeRole.trunkOne => node = 1
    | OddNodeRole.vine => isVine node
    | OddNodeRole.shortShootSource => isShortShootSource node
    | OddNodeRole.longShootSource => isLongShootSource node := by
  unfold isOdd at hOdd
  unfold classifyOddRole isVine isShortShootSource isLongShootSource
  by_cases h1 : node = 1
  · simp [h1]
  · by_cases h30 : node % 3 = 0
    · simp [h1, h30, hOdd]
    · by_cases h32 : node % 3 = 2
      · simp [h1, h32, hOdd]
      · simp [h1, h30, h32]
        omega

/-- Every short shoot strictly decreases its source. -/
theorem shortShootRaw_lt {node : Nat} (h : isShortShootSource node) :
    shortShootRaw node < node := by
  unfold isShortShootSource at h
  unfold shortShootRaw
  omega

/-- Every long shoot strictly increases its source (for `node ≥ 5`). -/
theorem longShootRaw_gt {node : Nat} (h : isLongShootSource node) :
    node < longShootRaw node := by
  unfold isLongShootSource at h
  unfold longShootRaw
  omega

end LeanStructural
