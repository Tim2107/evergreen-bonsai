import SeedDistanceSealing

/-!
# VineJointPairing: moving planting past the first red run, and pairing vines with joints

Pure arithmetic on natural numbers, with integers only where a numerator can be negative.
No outside result is used, except in the last section, where a published bound enters as an
explicit hypothesis.

A shoot is green (long) when `3 * next + 1 = 4 * node` and red (short) when `3 * next + 1 = 2 * node`.
Planting a bearer creates the seed `4 * bearer + 1`.

The node feeding the first green segment is called the joint's predecessor here only in prose;
in the statements, `joint` is the node at the end of the first green segment, which feeds the
first red shoot after it. The part from that joint to the vine is the tail.
-/

namespace LeanStructural

/-! ## Moving planting through the first red run -/

/-- A red shoot sends `2 * node + 1` to `2 * next + 1`. -/
theorem redShoot_double_plus_one {node nextNode : Nat}
    (hRed : 3 * nextNode + 1 = 2 * node) :
    3 * (2 * nextNode + 1) + 1 = 2 * (2 * node + 1) := by
  omega

/-- Planting a bearer and then taking one red shoot gives twice the bearer's green child, plus one. -/
theorem plant_then_redShoot {bearer greenChild plantedNext : Nat}
    (hGreen : 3 * greenChild + 1 = 4 * bearer)
    (hRed : 3 * plantedNext + 1 = 2 * (4 * bearer + 1)) :
    plantedNext = 2 * greenChild + 1 := by
  omega

/-- One red shoot on the planted side, when the planted node is `2 * other + 1`. -/
theorem redShoot_of_double_plus_one {other otherNext planted plantedNext : Nat}
    (hPlanted : planted = 2 * other + 1)
    (hOther : 3 * otherNext + 1 = 2 * other)
    (hPlantedStep : 3 * plantedNext + 1 = 2 * planted) :
    plantedNext = 2 * otherNext + 1 := by
  omega

theorem replicate_short_succ (count : Nat) :
    List.replicate (count + 1) SegmentStep.shortStep =
      SegmentStep.shortStep :: List.replicate count SegmentStep.shortStep := rfl

/-- Along equally long red runs, the relation `planted = 2 * other + 1` is preserved. -/
theorem redRun_preserves_double_plus_one :
    ∀ (count planted other plantedEnd otherEnd : Nat),
      planted = 2 * other + 1 →
      WalksTo (List.replicate count SegmentStep.shortStep) planted plantedEnd →
      WalksTo (List.replicate count SegmentStep.shortStep) other otherEnd →
      plantedEnd = 2 * otherEnd + 1 := by
  intro count
  induction count with
  | zero =>
    intro planted other plantedEnd otherEnd hRel hPlantedWalk hOtherWalk
    cases hPlantedWalk
    cases hOtherWalk
    exact hRel
  | succ count ih =>
    intro planted other plantedEnd otherEnd hRel hPlantedWalk hOtherWalk
    rw [replicate_short_succ] at hPlantedWalk hOtherWalk
    cases hPlantedWalk with
    | redShoot hPlantedStep hPlantedRest =>
      cases hOtherWalk with
      | redShoot hOtherStep hOtherRest =>
        have hNext := redShoot_of_double_plus_one hRel hOtherStep hPlantedStep
        exact ih _ _ _ _ hNext hPlantedRest hOtherRest

/-- A red run of `count + 1` red shoots splits into its first red shoot and `count` red shoots. -/
theorem walksTo_redRun_succ_split {count start finish : Nat}
    (hWalk : WalksTo (List.replicate (count + 1) SegmentStep.shortStep) start finish) :
    ∃ middle, 3 * middle + 1 = 2 * start ∧
      WalksTo (List.replicate count SegmentStep.shortStep) middle finish := by
  rw [replicate_short_succ] at hWalk
  cases hWalk with
  | redShoot hStep hRest => exact ⟨_, hStep, hRest⟩

/-- **Red start, neck and collar.** The bearer feeds the last green, whose child is `lastGreenNode`.
From there `finalRedCount` red shoots reach the vine (none for a neck). The planted seed
`4 * bearer + 1` starts a red run one longer than that final red run. The node reached after that
initial red run, which feeds the first green segment, is `2 * vine + 1`. -/
theorem redStart_nodeFeedingFirstGreen_eq_two_vine_add_one
    {bearer lastGreenNode vine startingSeed nodeFeedingFirstGreen finalRedCount : Nat}
    (hGreen : 3 * lastGreenNode + 1 = 4 * bearer)
    (hSeed : startingSeed = 4 * bearer + 1)
    (hFinalReds : WalksTo (List.replicate finalRedCount SegmentStep.shortStep) lastGreenNode vine)
    (hInitialReds : WalksTo (List.replicate (finalRedCount + 1) SegmentStep.shortStep)
      startingSeed nodeFeedingFirstGreen) :
    nodeFeedingFirstGreen = 2 * vine + 1 := by
  obtain ⟨plantedNext, hFirstRed, hRest⟩ := walksTo_redRun_succ_split hInitialReds
  have hPlanted : plantedNext = 2 * lastGreenNode + 1 := by
    apply plant_then_redShoot hGreen
    rw [← hSeed]
    exact hFirstRed
  exact redRun_preserves_double_plus_one finalRedCount plantedNext lastGreenNode
    nodeFeedingFirstGreen vine hPlanted hRest hFinalReds

/-- **Green start, vine-tip.** The bearer is the vine, so the node feeding the first green segment
is the starting seed itself, `4 * vine + 1`. -/
theorem greenStart_nodeFeedingFirstGreen_eq_four_vine_add_one
    {vine startingSeed : Nat} (hSeed : startingSeed = 4 * vine + 1) :
    startingSeed = 4 * vine + 1 := hSeed

/-- While the other node feeds a red shoot, the node `2 * other + 1` also feeds a red shoot. -/
theorem double_plus_one_feeds_red {other : Nat} (hRed : other % 3 = 2) :
    (2 * other + 1) % 3 = 2 := by
  omega

/-- When the other node feeds a green shoot, the node `2 * other + 1` is a vine. -/
theorem double_plus_one_is_vine {other : Nat} (hGreen : other % 3 = 1) :
    (2 * other + 1) % 3 = 0 := by
  omega

/-- When the other node is a vine, the node `2 * other + 1` feeds a green shoot. -/
theorem double_plus_one_feeds_green {other : Nat} (hVine : other % 3 = 0) :
    (2 * other + 1) % 3 = 1 := by
  omega

end LeanStructural

namespace LeanStructural

/-! ## The common numerator and the two denominators -/

/-- Common numerator of the part from the node feeding the first green segment to the vine:
`shootOffset - shootGrowth`. It can be negative, so it is an integer. -/
def commonNumerator (word : LimbWord) : Int :=
  (shootOffset word : Int) - (shootGrowth word : Int)

/-- Denominator for a green start: `4 * shootGrowth - pathDivision`. -/
def greenStartDenominator (word : LimbWord) : Int :=
  4 * (shootGrowth word : Int) - (pathDivision word : Int)

/-- Denominator for a red start, after planting has been moved past the initial red run:
`2 * shootGrowth - pathDivision`. -/
def redStartDenominator (word : LimbWord) : Int :=
  2 * (shootGrowth word : Int) - (pathDivision word : Int)

/-- Walk equation in integers: `division * vine + offset = growth * joint`. -/
theorem walksTo_offset_equation_int {word : LimbWord} {joint vine : Nat}
    (hWalk : WalksTo word joint vine) :
    (pathDivision word : Int) * vine + shootOffset word = (shootGrowth word : Int) * joint := by
  have h := walksTo_offset_equation hWalk
  exact_mod_cast h

/-- **Same numerator for both starting colours.** If the node feeding the first green segment is
`factor * vine + 1`, with `factor` equal to 4 (green start) or 2 (red start), then
`(factor * growth - division) * vine = offset - growth`. -/
theorem denominator_mul_vine_eq_commonNumerator {word : LimbWord} {joint vine factor : Nat}
    (hWalk : WalksTo word joint vine)
    (hJoint : joint = factor * vine + 1) :
    ((factor : Int) * shootGrowth word - pathDivision word) * vine = commonNumerator word := by
  have h := walksTo_offset_equation_int hWalk
  subst hJoint
  unfold commonNumerator
  have hCast : ((factor * vine + 1 : Nat) : Int) = (factor : Int) * vine + 1 := by
    push_cast
    rfl
  rw [hCast] at h
  have hDist : (shootGrowth word : Int) * ((factor : Int) * vine + 1) =
      (factor : Int) * shootGrowth word * vine + shootGrowth word := by
    rw [Int.mul_add, Int.mul_one, ← Int.mul_assoc, Int.mul_comm (shootGrowth word : Int) (factor : Int),
      Int.mul_assoc]
  rw [hDist] at h
  rw [Int.sub_mul, Int.mul_assoc, ← Int.mul_assoc]
  omega

/-- Green start: `greenStartDenominator * vine = commonNumerator`. -/
theorem greenStart_denominator_mul_vine {word : LimbWord} {joint vine : Nat}
    (hWalk : WalksTo word joint vine) (hJoint : joint = 4 * vine + 1) :
    greenStartDenominator word * vine = commonNumerator word := by
  have h := denominator_mul_vine_eq_commonNumerator (factor := 4) hWalk hJoint
  unfold greenStartDenominator
  simpa using h

/-- Red start: `redStartDenominator * vine = commonNumerator`. -/
theorem redStart_denominator_mul_vine {word : LimbWord} {joint vine : Nat}
    (hWalk : WalksTo word joint vine) (hJoint : joint = 2 * vine + 1) :
    redStartDenominator word * vine = commonNumerator word := by
  have h := denominator_mul_vine_eq_commonNumerator (factor := 2) hWalk hJoint
  unfold redStartDenominator
  simpa using h

/-- The two denominators differ by `2 * shootGrowth`, a power of two. -/
theorem denominators_differ_by_power_of_two (word : LimbWord) :
    greenStartDenominator word - redStartDenominator word = ((2 * shootGrowth word : Nat) : Int) := by
  unfold greenStartDenominator redStartDenominator
  push_cast
  omega

theorem shootGrowth_eq_power (word : LimbWord) : shootGrowth word = 2 ^ totalDoublings word := rfl

/-- A power of two is even exactly when the exponent is positive; `2 * 2^k` is even. -/
theorem two_mul_shootGrowth_even (word : LimbWord) : (2 * shootGrowth word) % 2 = 0 := by
  omega

theorem pathDivision_odd (word : LimbWord) : pathDivision word % 2 = 1 := by
  unfold pathDivision
  rw [Nat.pow_mod]
  simp

theorem shootGrowth_even_or_one (word : LimbWord) : (2 * shootGrowth word) % 2 = 0 := by omega

/-- Both denominators are odd. -/
theorem greenStartDenominator_odd (word : LimbWord) : greenStartDenominator word % 2 = 1 := by
  unfold greenStartDenominator
  have hOdd := pathDivision_odd word
  have hGrowth : shootGrowth word = 2 ^ totalDoublings word := rfl
  omega

theorem redStartDenominator_odd (word : LimbWord) : redStartDenominator word % 2 = 1 := by
  unfold redStartDenominator
  have hOdd := pathDivision_odd word
  omega


/-- An odd divisor of twice a number divides that number. -/
theorem odd_dvd_of_dvd_two_mul {divisor value : Nat} (hOdd : divisor % 2 = 1)
    (hDvd : divisor ∣ 2 * value) : divisor ∣ value := by
  have hCop : Nat.Coprime divisor 2 := coprime_two_of_odd hOdd
  exact hCop.dvd_of_dvd_mul_left hDvd

/-- A divisor of a power of two is odd only when it is one. -/
theorem odd_divisor_of_two_pow :
    ∀ (exponent divisor : Nat), divisor ∣ 2 ^ exponent → divisor % 2 = 1 → divisor = 1 := by
  intro exponent
  induction exponent with
  | zero =>
    intro divisor hDvd _
    exact Nat.dvd_one.mp hDvd
  | succ exponent ih =>
    intro divisor hDvd hOdd
    rw [Nat.pow_succ, Nat.mul_comm] at hDvd
    exact ih divisor (odd_dvd_of_dvd_two_mul hOdd hDvd) hOdd

/-- The absolute value of the green-start denominator is odd. -/
theorem greenStartDenominator_natAbs_odd (word : LimbWord) :
    (greenStartDenominator word).natAbs % 2 = 1 := by
  have h := greenStartDenominator_odd word
  omega

theorem redStartDenominator_natAbs_odd (word : LimbWord) :
    (redStartDenominator word).natAbs % 2 = 1 := by
  have h := redStartDenominator_odd word
  omega

/-- **The two denominators of the same structure are coprime.** -/
theorem denominators_coprime (word : LimbWord) :
    Nat.gcd (greenStartDenominator word).natAbs (redStartDenominator word).natAbs = 1 := by
  have hDiff := denominators_differ_by_power_of_two word
  have hPow : 2 * shootGrowth word = 2 ^ (totalDoublings word + 1) := by
    rw [shootGrowth_eq_power, Nat.pow_succ, Nat.mul_comm]
  -- a common divisor divides the difference, a power of two
  have hDvdDiff :
      ((Nat.gcd (greenStartDenominator word).natAbs (redStartDenominator word).natAbs : Nat) : Int) ∣
        greenStartDenominator word - redStartDenominator word := by
    apply Int.dvd_sub
    · have h1 : Nat.gcd (greenStartDenominator word).natAbs (redStartDenominator word).natAbs ∣
          (greenStartDenominator word).natAbs := Nat.gcd_dvd_left _ _
      have h2 : ((greenStartDenominator word).natAbs : Int) ∣ greenStartDenominator word :=
        Int.natAbs_dvd.mpr (Int.dvd_refl _)
      exact Int.dvd_trans (Int.ofNat_dvd.mpr h1) h2
    · have h1 : Nat.gcd (greenStartDenominator word).natAbs (redStartDenominator word).natAbs ∣
          (redStartDenominator word).natAbs := Nat.gcd_dvd_right _ _
      have h2 : ((redStartDenominator word).natAbs : Int) ∣ redStartDenominator word :=
        Int.natAbs_dvd.mpr (Int.dvd_refl _)
      exact Int.dvd_trans (Int.ofNat_dvd.mpr h1) h2
  rw [hDiff, hPow] at hDvdDiff
  have hDvdNat : Nat.gcd (greenStartDenominator word).natAbs (redStartDenominator word).natAbs ∣
      2 ^ (totalDoublings word + 1) := Int.ofNat_dvd.mp hDvdDiff
  have hDvdGreen : Nat.gcd (greenStartDenominator word).natAbs (redStartDenominator word).natAbs ∣
      (greenStartDenominator word).natAbs := Nat.gcd_dvd_left _ _
  have hDvdGcd : Nat.gcd (greenStartDenominator word).natAbs (redStartDenominator word).natAbs ∣
      (greenStartDenominator word).natAbs := hDvdGreen
  have hOddGcd : Nat.gcd (greenStartDenominator word).natAbs (redStartDenominator word).natAbs % 2 = 1 := by
    have hOdd := greenStartDenominator_natAbs_odd word
    rcases Nat.mod_two_eq_zero_or_one
        (Nat.gcd (greenStartDenominator word).natAbs (redStartDenominator word).natAbs) with h | h
    · exfalso
      have hTwo : 2 ∣ (greenStartDenominator word).natAbs :=
        Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h) hDvdGcd
      have := Nat.mod_eq_zero_of_dvd hTwo
      omega
    · exact h
  exact odd_divisor_of_two_pow _ _ hDvdNat hOddGcd

/-! ## Example `G2R2` -/

def greenTwoRedTwo : LimbWord :=
  [SegmentStep.longStep, SegmentStep.longStep, SegmentStep.shortStep, SegmentStep.shortStep]

theorem greenTwoRedTwo_values :
    shootGrowth greenTwoRedTwo = 64 ∧ pathDivision greenTwoRedTwo = 81 ∧
      shootOffset greenTwoRedTwo = 73 := by
  decide

/-- `81 * vine = 64 * joint - 73`, written without subtraction. -/
theorem greenTwoRedTwo_equation {joint vine : Nat} (hWalk : WalksTo greenTwoRedTwo joint vine) :
    81 * vine + 73 = 64 * joint := by
  have h := walksTo_offset_equation hWalk
  have hv := greenTwoRedTwo_values
  rw [hv.1, hv.2.1, hv.2.2] at h
  exact h

theorem greenTwoRedTwo_commonNumerator : commonNumerator greenTwoRedTwo = 9 := by
  unfold commonNumerator
  have hv := greenTwoRedTwo_values
  rw [hv.1, hv.2.2]
  decide

theorem greenTwoRedTwo_denominators :
    greenStartDenominator greenTwoRedTwo = 175 ∧ redStartDenominator greenTwoRedTwo = 47 := by
  unfold greenStartDenominator redStartDenominator
  have hv := greenTwoRedTwo_values
  rw [hv.1, hv.2.1]
  decide

/-- Vine candidate: `175 * vine = 9`. -/
theorem greenTwoRedTwo_vine_candidate {joint vine : Nat}
    (hWalk : WalksTo greenTwoRedTwo joint vine) (hJoint : joint = 4 * vine + 1) :
    175 * (vine : Int) = 9 := by
  have h := greenStart_denominator_mul_vine hWalk hJoint
  rw [greenTwoRedTwo_denominators.1, greenTwoRedTwo_commonNumerator] at h
  exact h

/-- Collar candidate, measured at the node feeding the first green segment: `47 * vine = 9`. -/
theorem greenTwoRedTwo_collar_candidate {joint vine : Nat}
    (hWalk : WalksTo greenTwoRedTwo joint vine) (hJoint : joint = 2 * vine + 1) :
    47 * (vine : Int) = 9 := by
  have h := redStart_denominator_mul_vine hWalk hJoint
  rw [greenTwoRedTwo_denominators.2, greenTwoRedTwo_commonNumerator] at h
  exact h


/-! ## Removing the initial green run -/

/-- One initial green shoot multiplies the common numerator by three. -/
theorem commonNumerator_green_cons (rest : LimbWord) :
    commonNumerator (SegmentStep.longStep :: rest) = 3 * commonNumerator rest := by
  unfold commonNumerator
  rw [shootOffset_cons, shootGrowth_cons]
  have hCost : doublingCost SegmentStep.longStep = 2 := rfl
  rw [hCost]
  have hPow : (2 : Nat) ^ 2 = 4 := rfl
  rw [hPow]
  have hGrowth : shootGrowth rest = 2 ^ totalDoublings rest := rfl
  have hCast : ((2 ^ totalDoublings rest : Nat) : Int) = (shootGrowth rest : Int) := by
    rw [hGrowth]
  push_cast at hCast ⊢
  omega

/-- **Removing the initial green run removes exactly one factor three per green shoot.**
What remains is the common numerator of the tail, which starts at the first red shoot. -/
theorem commonNumerator_initialGreenRun :
    ∀ (greenCount : Nat) (tail : LimbWord),
      commonNumerator (List.replicate greenCount SegmentStep.longStep ++ tail) =
        (3 : Int) ^ greenCount * commonNumerator tail := by
  intro greenCount
  induction greenCount with
  | zero =>
    intro tail
    simp
  | succ greenCount ih =>
    intro tail
    rw [List.replicate_succ, List.cons_append, commonNumerator_green_cons, ih tail,
      Int.pow_succ]
    simp [Int.mul_comm, Int.mul_left_comm]

/-- The tail numerator, generated from `-1`: each shoot multiplies by 2 (red) or 4 (green)
and adds the next power of three. The index counts the shoots already taken. -/
def tailNumeratorFrom (index : Nat) (current : Int) : LimbWord → Int
  | [] => current
  | shoot :: rest =>
    tailNumeratorFrom (index + 1)
      ((if shoot = SegmentStep.shortStep then 2 else 4) * current + (3 : Int) ^ index) rest

/-- Tail numerator, starting from `-1` before the first tail shoot. -/
def tailNumerator (tail : LimbWord) : Int := tailNumeratorFrom 0 (-1) tail



/-- Factor of a shoot: 4 for green, 2 for red. -/
def shootFactorNat : SegmentStep → Nat
  | SegmentStep.longStep => 4
  | SegmentStep.shortStep => 2

theorem two_pow_doublingCost (shoot : SegmentStep) : 2 ^ doublingCost shoot = shootFactorNat shoot := by
  cases shoot <;> rfl

theorem shootOffset_append_shoot :
    ∀ (word : LimbWord) (shoot : SegmentStep),
      shootOffset (word ++ [shoot]) =
        2 ^ doublingCost shoot * shootOffset word + 3 ^ word.length := by
  intro word
  induction word with
  | nil =>
    intro shoot
    cases shoot <;> rfl
  | cons head rest ih =>
    intro shoot
    rw [List.cons_append, shootOffset_cons, shootOffset_cons, ih shoot, totalDoublings_append]
    simp only [List.length_cons, Nat.pow_succ, totalDoublings, Nat.pow_add]
    simp only [Nat.pow_zero, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    omega


/-- Appending one shoot: the common numerator is multiplied by the shoot factor and the
power of three of the earlier shoots is added. -/
theorem commonNumerator_append_shoot (word : LimbWord) (shoot : SegmentStep) :
    commonNumerator (word ++ [shoot]) =
      (shootFactorNat shoot : Int) * commonNumerator word + (3 : Int) ^ word.length := by
  unfold commonNumerator
  rw [shootOffset_append_shoot, shootGrowth, shootGrowth, totalDoublings_append, Nat.pow_add]
  have hShoot : 2 ^ totalDoublings [shoot] = shootFactorNat shoot := by
    cases shoot <;> rfl
  rw [two_pow_doublingCost, hShoot]
  push_cast
  rw [Int.mul_sub]
  generalize (shootFactorNat shoot : Int) = f
  generalize (2 ^ totalDoublings word) = g
  have hComm : (2 ^ totalDoublings word : Int) * f = f * (2 ^ totalDoublings word : Int) := Int.mul_comm _ _
  omega

/-- The front recursion, run from any index, appends shoots one by one. -/
theorem tailNumeratorFrom_append_shoot :
    ∀ (tail : LimbWord) (index : Nat) (current : Int) (shoot : SegmentStep),
      tailNumeratorFrom index current (tail ++ [shoot]) =
        (shootFactorNat shoot : Int) * tailNumeratorFrom index current tail +
          (3 : Int) ^ (index + tail.length) := by
  intro tail
  induction tail with
  | nil =>
    intro index current shoot
    cases shoot <;> simp [tailNumeratorFrom, shootFactorNat]
  | cons head rest ih =>
    intro index current shoot
    rw [List.cons_append]
    simp only [tailNumeratorFrom]
    rw [ih]
    simp only [List.length_cons]
    have hIdx : index + 1 + rest.length = index + (rest.length + 1) := by omega
    rw [hIdx]

/-- Running the front recursion from the common numerator of a prefix, at the index equal to
the prefix length, gives the common numerator of prefix followed by the remaining shoots. -/
theorem tailNumeratorFrom_prefix :
    ∀ (tail prefixWord : LimbWord),
      tailNumeratorFrom prefixWord.length (commonNumerator prefixWord) tail =
        commonNumerator (prefixWord ++ tail) := by
  intro tail
  induction tail with
  | nil =>
    intro prefixWord
    simp [tailNumeratorFrom]
  | cons shoot rest ih =>
    intro prefixWord
    simp only [tailNumeratorFrom]
    have hFactor : (if shoot = SegmentStep.shortStep then (2 : Int) else 4) =
        (shootFactorNat shoot : Int) := by
      cases shoot <;> rfl
    rw [hFactor]
    have hStep := commonNumerator_append_shoot prefixWord shoot
    rw [← hStep]
    have hLen : prefixWord.length + 1 = (prefixWord ++ [shoot]).length := by
      simp
    rw [hLen, ih (prefixWord ++ [shoot])]
    simp [List.append_assoc]

/-- The generated tail numerator equals the common numerator of the tail. -/
theorem tailNumerator_eq_commonNumerator (tail : LimbWord) :
    tailNumerator tail = commonNumerator tail := by
  have h := tailNumeratorFrom_prefix tail []
  have hEmpty : commonNumerator [] = -1 := by decide
  simpa [tailNumerator, hEmpty] using h


/-- A power of two is never divisible by three. -/
theorem two_pow_mod_three_ne_zero (exponent : Nat) : 2 ^ exponent % 3 ≠ 0 := by
  induction exponent with
  | zero => decide
  | succ exponent ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    have h := Nat.mod_lt (2 ^ exponent) (by decide : 0 < 3)
    have hCases : 2 ^ exponent % 3 = 1 ∨ 2 ^ exponent % 3 = 2 := by omega
    rcases hCases with h1 | h2
    · rw [h1]; decide
    · rw [h2]; decide

/-- A tail that starts with a red shoot has a common numerator not divisible by three. -/
theorem commonNumerator_red_cons_not_dvd_three (rest : LimbWord) :
    ¬ (3 : Int) ∣ commonNumerator (SegmentStep.shortStep :: rest) := by
  intro hDvd
  have hGrowth : shootGrowth rest = 2 ^ totalDoublings rest := rfl
  have hNot := two_pow_mod_three_ne_zero (totalDoublings rest)
  have hExpr : commonNumerator (SegmentStep.shortStep :: rest) =
      3 * (shootOffset rest : Int) - (shootGrowth rest : Int) := by
    unfold commonNumerator
    rw [shootOffset_cons, shootGrowth_cons]
    have hCost : doublingCost SegmentStep.shortStep = 1 := rfl
    rw [hCost, Nat.pow_one]
    have hCast : ((2 ^ totalDoublings rest : Nat) : Int) = (shootGrowth rest : Int) := by rw [hGrowth]
    push_cast
    have hSame : (2 : Int) ^ totalDoublings rest = (shootGrowth rest : Int) := hCast
    rw [hSame]
    omega
  have hGrowthDvd : (3 : Int) ∣ (shootGrowth rest : Int) := by
    have hSum : (shootGrowth rest : Int) =
        3 * (shootOffset rest : Int) - commonNumerator (SegmentStep.shortStep :: rest) := by
      omega
    rw [hSum]
    exact Int.dvd_sub (Int.dvd_mul_right 3 _) hDvd
  have hNat : 3 ∣ shootGrowth rest := Int.ofNat_dvd.mp hGrowthDvd
  rw [hGrowth] at hNat
  exact hNot (Nat.mod_eq_zero_of_dvd hNat)

/-- **Exactly one factor three per initial green shoot.** If the tail starts with a red shoot,
the common numerator of the initial green run followed by the tail is divisible by `3^greenCount`
and not by `3^(greenCount+1)`. -/
theorem commonNumerator_initialGreenRun_exact (greenCount : Nat) (rest : LimbWord) :
    commonNumerator (List.replicate greenCount SegmentStep.longStep ++
        SegmentStep.shortStep :: rest) =
      (3 : Int) ^ greenCount * commonNumerator (SegmentStep.shortStep :: rest) ∧
    ¬ (3 : Int) ∣ commonNumerator (SegmentStep.shortStep :: rest) :=
  ⟨commonNumerator_initialGreenRun greenCount _, commonNumerator_red_cons_not_dvd_three rest⟩


/-! ## Reading the colours back from the numerator -/

theorem three_pow_int_odd : ∀ exponent : Nat, ((3 : Int) ^ exponent) % 2 = 1 := by
  intro exponent
  induction exponent with
  | zero => decide
  | succ exponent ih =>
    rw [Int.pow_succ, Int.mul_emod, ih]
    decide

/-- Every common numerator is odd. -/
theorem commonNumerator_odd : ∀ (length : Nat) (tail : LimbWord), tail.length = length →
    commonNumerator tail % 2 = 1 := by
  intro length
  induction length with
  | zero =>
    intro tail hLen
    have : tail = [] := List.eq_nil_of_length_eq_zero hLen
    subst this
    decide
  | succ length ih =>
    intro tail hLen
    have hNe : tail ≠ [] := by
      intro h
      subst h
      simp at hLen
    obtain ⟨word, shoot, hSplit⟩ : ∃ word shoot, tail = List.concat word shoot := by
      rcases List.eq_nil_or_concat tail with hNil | hCat
      · exact absurd hNil hNe
      · exact hCat
    subst hSplit
    rw [List.concat_eq_append, commonNumerator_append_shoot]
    have hWordLen : word.length = length := by
      have := hLen
      simp [List.concat_eq_append] at this
      omega
    have ihWord := ih word hWordLen
    have hFactor : (shootFactorNat shoot : Int) % 2 = 0 := by
      cases shoot <;> decide
    rw [Int.add_emod, Int.mul_emod, hFactor, three_pow_int_odd]
    simp

theorem commonNumerator_odd' (tail : LimbWord) : commonNumerator tail % 2 = 1 :=
  commonNumerator_odd tail.length tail rfl


/-- Subtracting the last added power of three leaves the previous numerator times 2 or 4. -/
theorem numerator_sub_last_power (word : LimbWord) (shoot : SegmentStep) :
    commonNumerator (List.concat word shoot) - (3 : Int) ^ word.length =
      (shootFactorNat shoot : Int) * commonNumerator word := by
  rw [List.concat_eq_append, commonNumerator_append_shoot]
  omega

/-- Twice an odd integer is divisible by two but not by four. -/
theorem two_mul_odd_mod_four {value : Int} (hOdd : value % 2 = 1) :
    (2 * value) % 4 = 2 := by
  omega

/-- Four times an odd integer is divisible by four. -/
theorem four_mul_odd_mod_four {value : Int} (hOdd : value % 2 = 1) :
    (4 * value) % 4 = 0 := by
  omega

/-- **The last colour is read back from the numerator.** Given the length, subtracting the last
power of three leaves a multiple of four exactly when the last shoot is green. -/
theorem last_shoot_green_iff_four_dvd (word : LimbWord) (shoot : SegmentStep) :
    (4 : Int) ∣ (commonNumerator (List.concat word shoot) - (3 : Int) ^ word.length) ↔
      shoot = SegmentStep.longStep := by
  rw [numerator_sub_last_power]
  have hOdd := commonNumerator_odd' word
  constructor
  · intro hDvd
    cases shoot with
    | longStep => rfl
    | shortStep =>
      exfalso
      have hFactor : (shootFactorNat SegmentStep.shortStep : Int) = 2 := rfl
      rw [hFactor] at hDvd
      have hMod := two_mul_odd_mod_four hOdd
      have hZero : (2 * commonNumerator word) % 4 = 0 := Int.emod_eq_zero_of_dvd hDvd
      omega
  · intro hGreen
    subst hGreen
    have hFactor : (shootFactorNat SegmentStep.longStep : Int) = 4 := rfl
    rw [hFactor]
    exact Int.dvd_mul_right 4 _

/-- The previous numerator is recovered by dividing by the factor of the last shoot. -/
theorem previous_numerator_recovered (word : LimbWord) (shoot : SegmentStep) :
    (commonNumerator (List.concat word shoot) - (3 : Int) ^ word.length) /
        (shootFactorNat shoot : Int) = commonNumerator word := by
  rw [numerator_sub_last_power]
  have hFactor : (shootFactorNat shoot : Int) ≠ 0 := by
    cases shoot <;> decide
  exact Int.mul_ediv_cancel_left _ hFactor

/-- **Given its length, the numerator determines the tail.** Two tails of the same length with the
same common numerator are equal. -/
theorem tail_eq_of_commonNumerator_eq :
    ∀ (length : Nat) (first second : LimbWord),
      first.length = length → second.length = length →
      commonNumerator first = commonNumerator second → first = second := by
  intro length
  induction length with
  | zero =>
    intro first second hFirst hSecond _
    rw [List.eq_nil_of_length_eq_zero hFirst, List.eq_nil_of_length_eq_zero hSecond]
  | succ length ih =>
    intro first second hFirst hSecond hNum
    obtain ⟨firstWord, firstShoot, hFirstSplit⟩ : ∃ word shoot, first = List.concat word shoot := by
      rcases List.eq_nil_or_concat first with hNil | hCat
      · subst hNil; simp at hFirst
      · exact hCat
    obtain ⟨secondWord, secondShoot, hSecondSplit⟩ : ∃ word shoot, second = List.concat word shoot := by
      rcases List.eq_nil_or_concat second with hNil | hCat
      · subst hNil; simp at hSecond
      · exact hCat
    subst hFirstSplit
    subst hSecondSplit
    have hFirstLen : firstWord.length = length := by
      simp [List.concat_eq_append] at hFirst
      omega
    have hSecondLen : secondWord.length = length := by
      simp [List.concat_eq_append] at hSecond
      omega
    have hLenEq : firstWord.length = secondWord.length := by omega
    have hGreenFirst := last_shoot_green_iff_four_dvd firstWord firstShoot
    have hGreenSecond := last_shoot_green_iff_four_dvd secondWord secondShoot
    have hSameDiff :
        commonNumerator (List.concat firstWord firstShoot) - (3 : Int) ^ firstWord.length =
        commonNumerator (List.concat secondWord secondShoot) - (3 : Int) ^ secondWord.length := by
      rw [hNum, hLenEq]
    have hShoot : firstShoot = secondShoot := by
      cases firstShoot <;> cases secondShoot
      · rfl
      · exfalso
        have hDiv : (4 : Int) ∣
            commonNumerator (List.concat secondWord SegmentStep.longStep) -
              (3 : Int) ^ secondWord.length :=
          hGreenSecond.mpr rfl
        have hDivFirst : (4 : Int) ∣
            commonNumerator (List.concat firstWord SegmentStep.shortStep) -
              (3 : Int) ^ firstWord.length := by
          rw [hSameDiff]
          exact hDiv
        have := hGreenFirst.mp hDivFirst
        cases this
      · exfalso
        have hDiv : (4 : Int) ∣
            commonNumerator (List.concat firstWord SegmentStep.longStep) -
              (3 : Int) ^ firstWord.length :=
          hGreenFirst.mpr rfl
        have hDivSecond : (4 : Int) ∣
            commonNumerator (List.concat secondWord SegmentStep.shortStep) -
              (3 : Int) ^ secondWord.length := by
          rw [← hSameDiff]
          exact hDiv
        have := hGreenSecond.mp hDivSecond
        cases this
      · rfl
    subst hShoot
    have hPrev : commonNumerator firstWord = commonNumerator secondWord := by
      have h1 := previous_numerator_recovered firstWord firstShoot
      have h2 := previous_numerator_recovered secondWord firstShoot
      rw [← h1, ← h2, hNum, hFirstLen, hSecondLen]
    have hWord := ih firstWord secondWord hFirstLen hSecondLen hPrev
    rw [hWord]


/-! ## Pairing odd vines with joints -/

/-- Number of times `prime` divides `value`, computed with fuel. -/
def factorCountFuel (prime : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, value =>
      if prime ≥ 2 ∧ value % prime = 0 ∧ value ≠ 0 then
        factorCountFuel prime fuel (value / prime) + 1
      else 0

def factorCount (prime value : Nat) : Nat := factorCountFuel prime value value

def removeFactors (prime value : Nat) : Nat := value / prime ^ factorCount prime value

/-- Planting exponent read from the remaining factor: 2 for a green start, 1 for a red start. -/
def startExponent (factor : Nat) : Nat := if factor % 3 = 1 then 2 else 1

/-- Joint required by an odd vine. -/
def requiredJoint (vine : Nat) : Nat :=
  let greens := factorCount 3 vine
  let factor := removeFactors 3 vine
  1 + factor * 2 ^ (2 * greens + startExponent factor)

/-- Vine required by a joint. -/
def requiredVine (joint : Nat) : Nat :=
  let twos := factorCount 2 (joint - 1)
  let factor := removeFactors 2 (joint - 1)
  factor * 3 ^ ((twos - 1) / 2)


/-- `factorCount` agrees with one division step when the prime divides the value. -/
theorem factorCountFuel_step {prime fuel value : Nat}
    (hPrime : prime ≥ 2) (hDiv : value % prime = 0) (hNe : value ≠ 0) :
    factorCountFuel prime (fuel + 1) value = factorCountFuel prime fuel (value / prime) + 1 := by
  simp [factorCountFuel, hPrime, hDiv, hNe]

theorem factorCountFuel_stop {prime fuel value : Nat}
    (h : ¬ (prime ≥ 2 ∧ value % prime = 0 ∧ value ≠ 0)) :
    factorCountFuel prime (fuel + 1) value = 0 := by
  simp [factorCountFuel, h]

/-- Fuel at least as large as the value does not change the count. -/
theorem factorCountFuel_enough :
    ∀ (value fuel prime : Nat), value ≤ fuel →
      factorCountFuel prime fuel value = factorCountFuel prime value value := by
  intro value
  induction value using Nat.strongRecOn with
  | ind value ih =>
    intro fuel prime hLe
    cases value with
    | zero =>
      cases fuel with
      | zero => rfl
      | succ fuel =>
        by_cases hPrime : prime ≥ 2 <;> simp [factorCountFuel, hPrime]
    | succ value =>
      cases fuel with
      | zero => omega
      | succ fuel =>
        by_cases hCond : prime ≥ 2 ∧ (value + 1) % prime = 0
        · have hPrime := hCond.1
          have hDiv := hCond.2
          have hNe : value + 1 ≠ 0 := by omega
          rw [factorCountFuel_step hPrime hDiv hNe, factorCountFuel_step hPrime hDiv hNe]
          have hLt : (value + 1) / prime < value + 1 := Nat.div_lt_self (by omega) hPrime
          have hQuotFuel : (value + 1) / prime ≤ fuel := by omega
          rw [ih ((value + 1) / prime) hLt fuel prime hQuotFuel]
          rw [ih ((value + 1) / prime) hLt value prime (by omega)]
        · have hStop : ¬ (prime ≥ 2 ∧ (value + 1) % prime = 0 ∧ value + 1 ≠ 0) := by
            intro h
            exact hCond ⟨h.1, h.2.1⟩
          rw [factorCountFuel_stop hStop, factorCountFuel_stop hStop]

theorem factorCountFuel_eq_factorCount {prime fuel value : Nat} (hLe : value ≤ fuel) :
    factorCountFuel prime fuel value = factorCount prime value :=
  factorCountFuel_enough value fuel prime hLe

/-- If the prime divides a positive value, the count is one more than the count of the quotient. -/
theorem factorCount_step {prime value : Nat} (hPrime : prime ≥ 2) (hDiv : value % prime = 0)
    (hPos : value ≠ 0) :
    factorCount prime value = factorCount prime (value / prime) + 1 := by
  unfold factorCount
  cases value with
  | zero => exact absurd rfl hPos
  | succ value =>
    rw [factorCountFuel_step hPrime hDiv hPos]
    have hLt : (value + 1) / prime < value + 1 := Nat.div_lt_self (by omega) hPrime
    exact congrArg (· + 1) (factorCountFuel_eq_factorCount (by omega))

/-- If the prime does not divide the value, the count is zero. -/
theorem factorCount_zero_of_not_dvd {prime value : Nat} (hNot : value % prime ≠ 0) :
    factorCount prime value = 0 := by
  unfold factorCount
  cases value with
  | zero =>
    simp at hNot
  | succ value =>
    apply factorCountFuel_stop
    intro h
    exact hNot h.2.1


/-- The removed power divides the value. -/
theorem pow_factorCount_dvd : ∀ (value prime : Nat), prime ≥ 2 →
    prime ^ factorCount prime value ∣ value := by
  intro value
  induction value using Nat.strongRecOn with
  | ind value ih =>
    intro prime hPrime
    by_cases hPos : value = 0
    · subst hPos
      exact Nat.dvd_zero _
    · by_cases hDiv : value % prime = 0
      · have hStep := factorCount_step hPrime hDiv hPos
        have hLt : value / prime < value := Nat.div_lt_self (Nat.pos_of_ne_zero hPos) hPrime
        have ihQuot := ih (value / prime) hLt prime hPrime
        have hMul : value / prime * prime = value := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hDiv)
        rw [hStep, Nat.pow_succ]
        have hDvdMul : prime ^ factorCount prime (value / prime) * prime ∣ value / prime * prime :=
          Nat.mul_dvd_mul_right ihQuot prime
        rw [hMul] at hDvdMul
        exact hDvdMul
      · rw [factorCount_zero_of_not_dvd hDiv, Nat.pow_zero]
        exact Nat.one_dvd _

theorem value_eq_pow_mul_removeFactors {prime value : Nat} (hPrime : prime ≥ 2) :
    value = prime ^ factorCount prime value * removeFactors prime value := by
  unfold removeFactors
  exact (Nat.mul_div_cancel' (pow_factorCount_dvd value prime hPrime)).symm

/-- The remaining factor is not divisible by the prime, when the value is positive. -/
theorem removeFactors_not_dvd : ∀ (value prime : Nat), prime ≥ 2 → value ≠ 0 →
    removeFactors prime value % prime ≠ 0 := by
  intro value
  induction value using Nat.strongRecOn with
  | ind value ih =>
    intro prime hPrime hPos
    by_cases hDiv : value % prime = 0
    · have hStep := factorCount_step hPrime hDiv hPos
      have hLt : value / prime < value := Nat.div_lt_self (Nat.pos_of_ne_zero hPos) hPrime
      have hQuotPos : value / prime ≠ 0 := by
        intro hZero
        have hMul : value / prime * prime = value :=
          Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hDiv)
        rw [hZero, Nat.zero_mul] at hMul
        exact hPos hMul.symm
      have ihQuot := ih (value / prime) hLt prime hPrime hQuotPos
      have hRemove : removeFactors prime value = removeFactors prime (value / prime) := by
        unfold removeFactors
        rw [hStep, Nat.pow_succ, Nat.mul_comm (prime ^ factorCount prime (value / prime)) prime,
          ← Nat.div_div_eq_div_mul]
      rw [hRemove]
      exact ihQuot
    · have hZero := factorCount_zero_of_not_dvd hDiv
      unfold removeFactors
      rw [hZero, Nat.pow_zero, Nat.div_one]
      exact hDiv


/-- A prime does not divide a product unless it divides one factor. Here specialised to 2 and 3. -/
theorem three_not_dvd_two_pow (exponent : Nat) : ¬ 3 ∣ 2 ^ exponent := by
  intro h
  exact two_pow_mod_three_ne_zero exponent (Nat.mod_eq_zero_of_dvd h)

theorem two_pow_mod_two_of_pos {exponent : Nat} (hPos : exponent ≥ 1) : 2 ^ exponent % 2 = 0 := by
  cases exponent with
  | zero => omega
  | succ exponent =>
    rw [Nat.pow_succ]
    omega

/-- Decomposition into a power of the prime and a remaining factor is unique. -/
theorem factorCount_unique {prime value exponent factor : Nat} (hPrime : prime = 2 ∨ prime = 3)
    (hValue : value = prime ^ exponent * factor) (hFactor : factor % prime ≠ 0) (hPos : value ≠ 0) :
    factorCount prime value = exponent ∧ removeFactors prime value = factor := by
  have hPrimeGe : prime ≥ 2 := by omega
  -- compare with the canonical decomposition
  have hCanon := value_eq_pow_mul_removeFactors (prime := prime) (value := value) hPrimeGe
  have hNot := removeFactors_not_dvd value prime hPrimeGe hPos
  -- if exponents differ, the larger power forces the other factor to be divisible
  have hExp : factorCount prime value = exponent := by
    rcases Nat.lt_trichotomy (factorCount prime value) exponent with hLt | hEq | hGt
    · exfalso
      -- prime divides removeFactors
      have hDiff : exponent = factorCount prime value + (exponent - factorCount prime value) := by omega
      have hPow : prime ^ exponent =
          prime ^ factorCount prime value * prime ^ (exponent - factorCount prime value) := by
        rw [← Nat.pow_add, ← hDiff]
      have hEq : prime ^ factorCount prime value * removeFactors prime value =
          prime ^ factorCount prime value * (prime ^ (exponent - factorCount prime value) * factor) := by
        calc prime ^ factorCount prime value * removeFactors prime value
            = value := hCanon.symm
          _ = prime ^ exponent * factor := hValue
          _ = prime ^ factorCount prime value * prime ^ (exponent - factorCount prime value) * factor := by
              rw [hPow]
          _ = prime ^ factorCount prime value * (prime ^ (exponent - factorCount prime value) * factor) := by
              rw [Nat.mul_assoc]
      have hCancel : removeFactors prime value =
          prime ^ (exponent - factorCount prime value) * factor :=
        Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) hEq
      have hDvd : prime ∣ removeFactors prime value := by
        rw [hCancel]
        have hExpPos : exponent - factorCount prime value ≥ 1 := by omega
        have hPowDvd : prime ∣ prime ^ (exponent - factorCount prime value) := by
          cases hE : exponent - factorCount prime value with
          | zero => omega
          | succ e =>
            rw [Nat.pow_succ]
            exact Nat.dvd_mul_left prime _
        exact Nat.dvd_mul_right_of_dvd hPowDvd factor
      exact hNot (Nat.mod_eq_zero_of_dvd hDvd)
    · exact hEq
    · exfalso
      have hDiff : factorCount prime value = exponent + (factorCount prime value - exponent) := by omega
      have hPow : prime ^ factorCount prime value =
          prime ^ exponent * prime ^ (factorCount prime value - exponent) := by
        rw [← Nat.pow_add, ← hDiff]
      have hEq : prime ^ exponent * factor =
          prime ^ exponent * (prime ^ (factorCount prime value - exponent) * removeFactors prime value) := by
        calc prime ^ exponent * factor
            = value := hValue.symm
          _ = prime ^ factorCount prime value * removeFactors prime value := hCanon
          _ = prime ^ exponent * prime ^ (factorCount prime value - exponent) * removeFactors prime value := by
              rw [hPow]
          _ = prime ^ exponent * (prime ^ (factorCount prime value - exponent) * removeFactors prime value) := by
              rw [Nat.mul_assoc]
      have hCancel : factor =
          prime ^ (factorCount prime value - exponent) * removeFactors prime value :=
        Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) hEq
      have hDvd : prime ∣ factor := by
        rw [hCancel]
        have hPowDvd : prime ∣ prime ^ (factorCount prime value - exponent) := by
          cases hE : factorCount prime value - exponent with
          | zero => omega
          | succ e =>
            rw [Nat.pow_succ]
            exact Nat.dvd_mul_left prime _
        exact Nat.dvd_mul_right_of_dvd hPowDvd _
      exact hFactor (Nat.mod_eq_zero_of_dvd hDvd)
  refine ⟨hExp, ?_⟩
  have hEq : prime ^ exponent * removeFactors prime value = prime ^ exponent * factor := by
    calc prime ^ exponent * removeFactors prime value
        = prime ^ factorCount prime value * removeFactors prime value := by rw [hExp]
      _ = value := hCanon.symm
      _ = prime ^ exponent * factor := hValue
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) hEq


/-- An odd multiple of three is `3` modulo `6`. -/
theorem odd_multiple_three_mod_six {vine : Nat} (hOdd : vine % 2 = 1) (hThree : vine % 3 = 0) :
    vine % 6 = 3 := by
  omega

theorem removeFactors_three_mod_three_ne_zero {vine : Nat} (hPos : vine ≠ 0) :
    removeFactors 3 vine % 3 ≠ 0 :=
  removeFactors_not_dvd vine 3 (by decide) hPos

theorem three_pow_mod_two : ∀ exponent : Nat, 3 ^ exponent % 2 = 1 := by
  intro exponent
  induction exponent with
  | zero => rfl
  | succ exponent ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]

theorem removeFactors_three_odd {vine : Nat} (hOdd : vine % 2 = 1) :
    removeFactors 3 vine % 2 = 1 := by
  have hEq := value_eq_pow_mul_removeFactors (prime := 3) (value := vine) (by decide)
  have hMod : vine % 2 =
      (3 ^ factorCount 3 vine % 2) * (removeFactors 3 vine % 2) % 2 := by
    conv => lhs; rw [hEq]
    rw [Nat.mul_mod]
  rw [hOdd, three_pow_mod_two] at hMod
  have hBound := Nat.mod_lt (removeFactors 3 vine) (by decide : 0 < 2)
  omega


theorem factorCount_pos_of_dvd {prime value : Nat} (hPrime : prime ≥ 2) (hPos : value ≠ 0)
    (hDiv : value % prime = 0) : factorCount prime value ≥ 1 := by
  rw [factorCount_step hPrime hDiv hPos]
  omega

theorem two_pow_mod_eight_of_ge_three {exponent : Nat} (h : exponent ≥ 3) : 2 ^ exponent % 8 = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, exponent = k + 3 := ⟨exponent - 3, by omega⟩
  rw [hk, Nat.pow_add]
  have : (2 : Nat) ^ 3 = 8 := rfl
  rw [this]
  omega

theorem two_pow_mod_three : ∀ exponent : Nat,
    2 ^ exponent % 3 = if exponent % 2 = 0 then 1 else 2 := by
  intro exponent
  induction exponent with
  | zero => rfl
  | succ exponent ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]
    by_cases h : exponent % 2 = 0
    · have : (exponent + 1) % 2 = 1 := by omega
      simp [h, this]
    · have : (exponent + 1) % 2 = 0 := by omega
      have h2 : exponent % 2 = 1 := by omega
      simp [h, this]

/-- The joint required by an odd vine is `17` modulo `24`. -/
theorem requiredJoint_mod_twentyfour {vine : Nat} (hOdd : vine % 2 = 1) (hThree : vine % 3 = 0)
    (hPos : vine ≠ 0) :
    requiredJoint vine % 24 = 17 := by
  have hGreens : factorCount 3 vine ≥ 1 := factorCount_pos_of_dvd (by decide) hPos hThree
  have hFactorOdd := removeFactors_three_odd hOdd
  have hFactorNot := removeFactors_three_mod_three_ne_zero hPos
  have hFactorMod : removeFactors 3 vine % 3 = 1 ∨ removeFactors 3 vine % 3 = 2 := by
    have := Nat.mod_lt (removeFactors 3 vine) (by decide : 0 < 3)
    omega
  unfold requiredJoint
  simp only
  -- exponent at least 3
  have hExpGe : 2 * factorCount 3 vine + startExponent (removeFactors 3 vine) ≥ 3 := by
    unfold startExponent
    split <;> omega
  have hPow8 : 2 ^ (2 * factorCount 3 vine + startExponent (removeFactors 3 vine)) % 8 = 0 :=
    two_pow_mod_eight_of_ge_three hExpGe
  have hMod8 : (1 + removeFactors 3 vine * 2 ^ (2 * factorCount 3 vine + startExponent (removeFactors 3 vine))) % 8 = 1 := by
    rw [Nat.add_mod, Nat.mul_mod, hPow8]
    omega
  -- modulo 3
  have hMod3 : (1 + removeFactors 3 vine * 2 ^ (2 * factorCount 3 vine + startExponent (removeFactors 3 vine))) % 3 = 2 := by
    rw [Nat.add_mod, Nat.mul_mod, two_pow_mod_three]
    unfold startExponent
    rcases hFactorMod with h1 | h2
    · have hEven : (2 * factorCount 3 vine + 2) % 2 = 0 := by omega
      simp [h1, hEven]
    · have hOddExp : (2 * factorCount 3 vine + 1) % 2 = 1 := by omega
      simp [h2, hOddExp]
  omega


/-- A joint `17` modulo `24` has `joint - 1` divisible by `8`, so at least three factors of two. -/
theorem joint_sub_one_factorCount_two {joint : Nat} (hJoint : joint % 24 = 17) :
    factorCount 2 (joint - 1) ≥ 3 := by
  have hDiv : (joint - 1) % 8 = 0 := by omega
  have hPos : joint - 1 ≠ 0 := by omega
  -- divisible by 8 = 2^3
  have hEight : 2 ^ 3 ∣ joint - 1 := by
    have : (2 : Nat) ^ 3 = 8 := rfl
    rw [this]
    exact Nat.dvd_of_mod_eq_zero hDiv
  -- if count < 3, remaining factor would be even? use uniqueness
  have hDecomp := value_eq_pow_mul_removeFactors (prime := 2) (value := joint - 1) (by decide)
  by_cases hSmall : factorCount 2 (joint - 1) < 3
  · exfalso
    have hNot := removeFactors_not_dvd (joint - 1) 2 (by decide) hPos
    -- 2^3 divides 2^count * rest, count < 3, so 2 divides rest
    have hDvdRest : 2 ∣ removeFactors 2 (joint - 1) := by
      have hCount := factorCount 2 (joint - 1)
      have hCases : factorCount 2 (joint - 1) = 0 ∨ factorCount 2 (joint - 1) = 1 ∨
          factorCount 2 (joint - 1) = 2 := by omega
      rcases hCases with h0 | h1 | h2
      · rw [h0, Nat.pow_zero, Nat.one_mul] at hDecomp
        rw [← hDecomp]
        exact Nat.dvd_trans (by decide : 2 ∣ 2 ^ 3) hEight
      · -- 8 divides 2 * rest, so 4 divides rest
        have h8 : 8 ∣ 2 * removeFactors 2 (joint - 1) := by
          rw [h1, Nat.pow_one] at hDecomp
          rw [← hDecomp]
          have : (2 : Nat) ^ 3 = 8 := rfl
          rw [← this]
          exact hEight
        have h4 : 4 ∣ removeFactors 2 (joint - 1) := by
          rcases h8 with ⟨k, hk⟩
          exact ⟨k, by omega⟩
        exact Nat.dvd_trans (by decide : 2 ∣ 4) h4
      · have h8 : 8 ∣ 4 * removeFactors 2 (joint - 1) := by
          have hPow : (2 : Nat) ^ 2 = 4 := rfl
          rw [h2, hPow] at hDecomp
          rw [← hDecomp]
          have : (2 : Nat) ^ 3 = 8 := rfl
          rw [← this]
          exact hEight
        have h2dvd : 2 ∣ removeFactors 2 (joint - 1) := by
          rcases h8 with ⟨k, hk⟩
          exact ⟨k, by omega⟩
        exact h2dvd
    exact hNot (Nat.mod_eq_zero_of_dvd hDvdRest)
  · omega


theorem startExponent_eq_one_or_two (factor : Nat) :
    startExponent factor = 1 ∨ startExponent factor = 2 := by
  unfold startExponent
  split <;> simp

/-- Going from an odd vine to its required joint and back recovers the vine. -/
theorem requiredVine_requiredJoint {vine : Nat} (hOdd : vine % 2 = 1) (hThree : vine % 3 = 0)
    (hPos : vine ≠ 0) :
    requiredVine (requiredJoint vine) = vine := by
  have hFactorOdd := removeFactors_three_odd hOdd
  have hFactorNot := removeFactors_three_mod_three_ne_zero hPos
  have hCanon := value_eq_pow_mul_removeFactors (prime := 3) (value := vine) (by decide)
  have hJoint : requiredJoint vine - 1 =
      2 ^ (2 * factorCount 3 vine + startExponent (removeFactors 3 vine)) * removeFactors 3 vine := by
    unfold requiredJoint
    simp only
    rw [Nat.mul_comm]
    omega
  have hFactorMod2 : removeFactors 3 vine % 2 ≠ 0 := by omega
  have hUnique := factorCount_unique (prime := 2)
    (value := requiredJoint vine - 1)
    (exponent := 2 * factorCount 3 vine + startExponent (removeFactors 3 vine))
    (factor := removeFactors 3 vine)
    (Or.inl rfl) hJoint hFactorMod2 (by
      have := requiredJoint_mod_twentyfour hOdd hThree hPos
      omega)
  unfold requiredVine
  simp only
  rw [hUnique.1, hUnique.2]
  have hExp := startExponent_eq_one_or_two (removeFactors 3 vine)
  have hDiv : (2 * factorCount 3 vine + startExponent (removeFactors 3 vine) - 1) / 2 =
      factorCount 3 vine := by
    rcases hExp with h | h <;> rw [h] <;> omega
  rw [hDiv]
  rw [Nat.mul_comm]
  exact hCanon.symm


theorem removeFactors_two_odd {value : Nat} (hPos : value ≠ 0) :
    removeFactors 2 value % 2 = 1 := by
  have h := removeFactors_not_dvd value 2 (by decide) hPos
  omega

theorem requiredVine_odd_multiple_three {joint : Nat} (hJoint : joint % 24 = 17) :
    requiredVine joint % 2 = 1 ∧ requiredVine joint % 3 = 0 ∧ requiredVine joint ≠ 0 := by
  have hTwos := joint_sub_one_factorCount_two hJoint
  have hPos : joint - 1 ≠ 0 := by omega
  have hOddFactor := removeFactors_two_odd hPos
  have hGreens : (factorCount 2 (joint - 1) - 1) / 2 ≥ 1 := by omega
  unfold requiredVine
  simp only
  have hThreePowOdd := three_pow_mod_two ((factorCount 2 (joint - 1) - 1) / 2)
  constructor
  · rw [Nat.mul_mod, hOddFactor, hThreePowOdd]
  · constructor
    · have hPow : 3 ^ ((factorCount 2 (joint - 1) - 1) / 2) % 3 = 0 := by
        cases hG : (factorCount 2 (joint - 1) - 1) / 2 with
        | zero => omega
        | succ g =>
          rw [Nat.pow_succ]
          omega
      rw [Nat.mul_mod, hPow]
      simp
    · have hFactorPos : removeFactors 2 (joint - 1) ≠ 0 := by omega
      exact Nat.mul_ne_zero hFactorPos ((Nat.pos_iff_ne_zero.mp (Nat.pow_pos (by decide : 0 < 3))))

/-- The factor of two count of `joint - 1` splits as twice the green count plus one or two. -/
theorem twos_split {joint : Nat} (hJoint : joint % 24 = 17) :
    factorCount 2 (joint - 1) =
      2 * ((factorCount 2 (joint - 1) - 1) / 2) +
        (factorCount 2 (joint - 1) - 2 * ((factorCount 2 (joint - 1) - 1) / 2)) ∧
    (factorCount 2 (joint - 1) - 2 * ((factorCount 2 (joint - 1) - 1) / 2) = 1 ∨
      factorCount 2 (joint - 1) - 2 * ((factorCount 2 (joint - 1) - 1) / 2) = 2) := by
  have hTwos := joint_sub_one_factorCount_two hJoint
  constructor
  · omega
  · omega


theorem joint_sub_one_mod_three {joint : Nat} (hJoint : joint % 24 = 17) : (joint - 1) % 3 = 1 := by
  omega

/-- The remaining factor modulo three matches the parity of the number of twos. -/
theorem removeFactors_two_mod_three {joint : Nat} (hJoint : joint % 24 = 17) :
    (factorCount 2 (joint - 1) % 2 = 0 → removeFactors 2 (joint - 1) % 3 = 1) ∧
    (factorCount 2 (joint - 1) % 2 = 1 → removeFactors 2 (joint - 1) % 3 = 2) := by
  have hPos : joint - 1 ≠ 0 := by omega
  have hEq := value_eq_pow_mul_removeFactors (prime := 2) (value := joint - 1) (by decide)
  have hMod : (joint - 1) % 3 =
      (2 ^ factorCount 2 (joint - 1) % 3) * (removeFactors 2 (joint - 1) % 3) % 3 := by
    conv => lhs; rw [hEq]
    rw [Nat.mul_mod]
  rw [joint_sub_one_mod_three hJoint, two_pow_mod_three] at hMod
  have hBound := Nat.mod_lt (removeFactors 2 (joint - 1)) (by decide : 0 < 3)
  constructor
  · intro hEven
    simp [hEven] at hMod
    omega
  · intro hOdd
    simp [hOdd] at hMod
    omega

/-- The start exponent recovered from the remaining factor equals the leftover number of twos. -/
theorem startExponent_removeFactors_two {joint : Nat} (hJoint : joint % 24 = 17) :
    startExponent (removeFactors 2 (joint - 1)) =
      factorCount 2 (joint - 1) - 2 * ((factorCount 2 (joint - 1) - 1) / 2) := by
  have hTwos := joint_sub_one_factorCount_two hJoint
  have hMatch := removeFactors_two_mod_three hJoint
  unfold startExponent
  by_cases hEven : factorCount 2 (joint - 1) % 2 = 0
  · have hFactor := hMatch.1 hEven
    simp [hFactor]
    omega
  · have hOdd : factorCount 2 (joint - 1) % 2 = 1 := by omega
    have hFactor := hMatch.2 hOdd
    have hNe : ¬ removeFactors 2 (joint - 1) % 3 = 1 := by omega
    simp [hNe]
    omega


/-- Going from a joint `17` modulo `24` to its required vine and back recovers the joint. -/
theorem requiredJoint_requiredVine {joint : Nat} (hJoint : joint % 24 = 17) :
    requiredJoint (requiredVine joint) = joint := by
  have hProps := requiredVine_odd_multiple_three hJoint
  have hPos : joint - 1 ≠ 0 := by omega
  have hFactorNot3 : removeFactors 2 (joint - 1) % 3 ≠ 0 := by
    have hMatch := removeFactors_two_mod_three hJoint
    by_cases hEven : factorCount 2 (joint - 1) % 2 = 0
    · have := hMatch.1 hEven
      omega
    · have hOdd : factorCount 2 (joint - 1) % 2 = 1 := by omega
      have := hMatch.2 hOdd
      omega
  have hVine : requiredVine joint =
      3 ^ ((factorCount 2 (joint - 1) - 1) / 2) * removeFactors 2 (joint - 1) := by
    unfold requiredVine
    simp only
    rw [Nat.mul_comm]
  have hUnique := factorCount_unique (prime := 3) (value := requiredVine joint)
    (exponent := (factorCount 2 (joint - 1) - 1) / 2)
    (factor := removeFactors 2 (joint - 1))
    (Or.inr rfl) hVine hFactorNot3 hProps.2.2
  unfold requiredJoint
  simp only
  rw [hUnique.1, hUnique.2]
  rw [startExponent_removeFactors_two hJoint]
  have hTwos := joint_sub_one_factorCount_two hJoint
  have hSum : 2 * ((factorCount 2 (joint - 1) - 1) / 2) +
      (factorCount 2 (joint - 1) - 2 * ((factorCount 2 (joint - 1) - 1) / 2)) =
      factorCount 2 (joint - 1) := by
    omega
  rw [hSum]
  have hDecomp := value_eq_pow_mul_removeFactors (prime := 2) (value := joint - 1) (by decide)
  rw [Nat.mul_comm (removeFactors 2 (joint - 1))]
  omega

/-- **Bijection.** Every odd vine pairs with exactly one joint `17` modulo `24`, and conversely. -/
theorem vine_joint_pairing_bijection :
    (∀ vine, vine % 2 = 1 → vine % 3 = 0 → vine ≠ 0 →
      requiredJoint vine % 24 = 17 ∧ requiredVine (requiredJoint vine) = vine) ∧
    (∀ joint, joint % 24 = 17 →
      requiredVine joint % 2 = 1 ∧ requiredVine joint % 3 = 0 ∧
        requiredJoint (requiredVine joint) = joint) := by
  constructor
  · intro vine hOdd hThree hPos
    exact ⟨requiredJoint_mod_twentyfour hOdd hThree hPos,
      requiredVine_requiredJoint hOdd hThree hPos⟩
  · intro joint hJoint
    have h := requiredVine_odd_multiple_three hJoint
    exact ⟨h.1, h.2.1, requiredJoint_requiredVine hJoint⟩


/-- One green shoot multiplies one less than the node by `4/3`. -/
theorem greenShoot_sub_one {node nextNode : Nat}
    (hGreen : 3 * nextNode + 1 = 4 * node) (_hNode : node ≥ 1) (_hNext : nextNode ≥ 1) :
    3 * (nextNode - 1) = 4 * (node - 1) := by
  omega

/-- A run of green shoots multiplies one less than the node by `(4/3)` per shoot. -/
theorem greenRun_sub_one :
    ∀ (greenCount node joint : Nat),
      WalksTo (List.replicate greenCount SegmentStep.longStep) node joint →
      node ≥ 1 → joint ≥ 1 →
      3 ^ greenCount * (joint - 1) = 4 ^ greenCount * (node - 1) := by
  intro greenCount
  induction greenCount with
  | zero =>
    intro node joint hWalk _ _
    cases hWalk
    simp
  | succ greenCount ih =>
    intro node joint hWalk hNode hJoint
    rw [List.replicate_succ] at hWalk
    cases hWalk with
    | greenShoot hGreen hRest =>
      rename_i nextNode
      have hNextPos : nextNode ≥ 1 := by
        omega
      have hStep := greenShoot_sub_one hGreen hNode hNextPos
      have ihRest := ih nextNode joint hRest hNextPos hJoint
      rw [Nat.pow_succ, Nat.pow_succ]
      calc 3 ^ greenCount * 3 * (joint - 1)
          = 3 * (3 ^ greenCount * (joint - 1)) := by
            rw [Nat.mul_comm (3 ^ greenCount) 3, Nat.mul_assoc]
        _ = 3 * (4 ^ greenCount * (nextNode - 1)) := by rw [ihRest]
        _ = 4 ^ greenCount * (3 * (nextNode - 1)) := by
            simp [Nat.mul_left_comm]
        _ = 4 ^ greenCount * (4 * (node - 1)) := by rw [hStep]
        _ = 4 ^ greenCount * 4 * (node - 1) := by rw [Nat.mul_assoc]

/-- **Self-graft relation at the joint.** If the node feeding the first green segment is
`2^startExponent * vine + 1`, and `greenCount` green shoots lead to the joint, then
`(joint - 1) * 3^greenCount = 2^(2*greenCount + startExponent) * vine`. -/
theorem joint_relation_of_selfGraft {greenCount startExponent node joint vine : Nat}
    (hWalk : WalksTo (List.replicate greenCount SegmentStep.longStep) node joint)
    (hNode : node = 2 ^ startExponent * vine + 1) (hJoint : joint ≥ 1) :
    (joint - 1) * 3 ^ greenCount = 2 ^ (2 * greenCount + startExponent) * vine := by
  have hNodePos : node ≥ 1 := by omega
  have hRun := greenRun_sub_one greenCount node joint hWalk hNodePos hJoint
  have hInput : node - 1 = 2 ^ startExponent * vine := by omega
  rw [hInput] at hRun
  have hFour : 4 ^ greenCount = 2 ^ (2 * greenCount) := by
    rw [Nat.pow_mul]
  rw [hFour] at hRun
  rw [Nat.pow_add]
  calc (joint - 1) * 3 ^ greenCount
      = 3 ^ greenCount * (joint - 1) := Nat.mul_comm _ _
    _ = 2 ^ (2 * greenCount) * (2 ^ startExponent * vine) := hRun
    _ = 2 ^ (2 * greenCount) * 2 ^ startExponent * vine := by rw [Nat.mul_assoc]


/-- Multiplying by a number not divisible by three does not change the number of factors three. -/
theorem factorCount_three_mul_of_not_dvd {left right : Nat} (hLeft : left % 3 ≠ 0) (hLeftPos : left ≠ 0)
    (hRightPos : right ≠ 0) :
    factorCount 3 (left * right) = factorCount 3 right := by
  have hRight := value_eq_pow_mul_removeFactors (prime := 3) (value := right) (by decide)
  have hNot := removeFactors_not_dvd right 3 (by decide) hRightPos
  have hProd : left * right = 3 ^ factorCount 3 right * (left * removeFactors 3 right) := by
    calc left * right
        = left * (3 ^ factorCount 3 right * removeFactors 3 right) := by rw [← hRight]
      _ = 3 ^ factorCount 3 right * (left * removeFactors 3 right) := by
          simp [Nat.mul_left_comm]
  have hFactorNot : (left * removeFactors 3 right) % 3 ≠ 0 := by
    intro hZero
    have hDvd : 3 ∣ left * removeFactors 3 right := Nat.dvd_of_mod_eq_zero hZero
    have hMod : (left * removeFactors 3 right) % 3 = 0 := Nat.mod_eq_zero_of_dvd hDvd
    rw [Nat.mul_mod] at hMod
    have hL := Nat.mod_lt left (by decide : 0 < 3)
    have hR := Nat.mod_lt (removeFactors 3 right) (by decide : 0 < 3)
    have hLCases : left % 3 = 1 ∨ left % 3 = 2 := by omega
    have hRCases : removeFactors 3 right % 3 = 1 ∨ removeFactors 3 right % 3 = 2 := by omega
    rcases hLCases with h1 | h2
    · rcases hRCases with k1 | k2
      · rw [h1, k1] at hMod; omega
      · rw [h1, k2] at hMod; omega
    · rcases hRCases with k1 | k2
      · rw [h2, k1] at hMod; omega
      · rw [h2, k2] at hMod; omega
  have hProdPos : left * right ≠ 0 := Nat.mul_ne_zero hLeftPos hRightPos
  exact (factorCount_unique (Or.inr rfl) hProd hFactorNot hProdPos).1

theorem factorCount_three_pow_mul {exponent factor : Nat} (hFactor : factor % 3 ≠ 0)
    (hFactorPos : factor ≠ 0) :
    factorCount 3 (3 ^ exponent * factor) = exponent := by
  have hPos : 3 ^ exponent * factor ≠ 0 :=
    Nat.mul_ne_zero (Nat.pos_iff_ne_zero.mp (Nat.pow_pos (by decide))) hFactorPos
  exact (factorCount_unique (Or.inr rfl) rfl hFactor hPos).1

theorem factorCount_three_two_pow_mul {exponent vine : Nat} (hVinePos : vine ≠ 0) :
    factorCount 3 (2 ^ exponent * vine) = factorCount 3 vine := by
  apply factorCount_three_mul_of_not_dvd
  · exact two_pow_mod_three_ne_zero exponent
  · exact Nat.pos_iff_ne_zero.mp (Nat.pow_pos (by decide))
  · exact hVinePos


/-- If the joint feeds a red shoot, one less than the joint is not divisible by three. -/
theorem joint_sub_one_not_dvd_three {joint : Nat} (hRed : joint % 3 = 2) :
    (joint - 1) % 3 ≠ 0 := by
  omega

/-- **The joint of a self-graft is the joint required by its vine.**
The joint feeds the first red shoot after the initial green run of `greenCount` shoots, and the
node feeding that green run is `2^startExp * vine + 1`, with `startExp` equal to 2 for a green
start and 1 for a red start. -/
theorem selfGraft_joint_eq_requiredJoint
    {greenCount startExp node joint vine : Nat}
    (hWalk : WalksTo (List.replicate greenCount SegmentStep.longStep) node joint)
    (hNode : node = 2 ^ startExp * vine + 1)
    (hJointRed : joint % 3 = 2)
    (hStart : startExp = 1 ∨ startExp = 2)
    (hVinePos : vine ≠ 0) :
    joint = requiredJoint vine ∧ greenCount = factorCount 3 vine := by
  have hJointPos : joint ≥ 1 := by omega
  have hRel := joint_relation_of_selfGraft hWalk hNode hJointPos
  have hLeftNot := joint_sub_one_not_dvd_three hJointRed
  have hLeftPos : joint - 1 ≠ 0 := by omega
  have hCountLeft : factorCount 3 ((joint - 1) * 3 ^ greenCount) = greenCount := by
    rw [Nat.mul_comm]
    have hPow : 3 ^ greenCount * (joint - 1) = 3 ^ greenCount * (joint - 1) := rfl
    exact factorCount_three_pow_mul hLeftNot hLeftPos
  have hCountRight : factorCount 3 (2 ^ (2 * greenCount + startExp) * vine) = factorCount 3 vine :=
    factorCount_three_two_pow_mul hVinePos
  have hGreen : greenCount = factorCount 3 vine := by
    rw [← hCountLeft, hRel, hCountRight]
  -- now compare the remaining factors
  have hVineCanon := value_eq_pow_mul_removeFactors (prime := 3) (value := vine) (by decide)
  have hFactorNot := removeFactors_three_mod_three_ne_zero hVinePos
  have hJointEq : joint - 1 =
      2 ^ (2 * greenCount + startExp) * removeFactors 3 vine := by
    have hCancel : (joint - 1) * 3 ^ greenCount =
        (2 ^ (2 * greenCount + startExp) * removeFactors 3 vine) * 3 ^ greenCount := by
      calc (joint - 1) * 3 ^ greenCount
          = 2 ^ (2 * greenCount + startExp) * vine := hRel
        _ = 2 ^ (2 * greenCount + startExp) * (3 ^ factorCount 3 vine * removeFactors 3 vine) := by
            rw [← hVineCanon]
        _ = 2 ^ (2 * greenCount + startExp) * (3 ^ greenCount * removeFactors 3 vine) := by
            rw [← hGreen]
        _ = (2 ^ (2 * greenCount + startExp) * removeFactors 3 vine) * 3 ^ greenCount := by
            simp [Nat.mul_comm, Nat.mul_left_comm]
    exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) hCancel
  -- the start exponent is selected by the remaining factor modulo three
  have hJointMod : (joint - 1) % 3 = 1 := by omega
  have hPowMod := two_pow_mod_three (2 * greenCount + startExp)
  have hFactorMod : removeFactors 3 vine % 3 = 1 ∨ removeFactors 3 vine % 3 = 2 := by
    have := Nat.mod_lt (removeFactors 3 vine) (by decide : 0 < 3)
    omega
  have hModProd : (joint - 1) % 3 =
      (2 ^ (2 * greenCount + startExp) % 3) * (removeFactors 3 vine % 3) % 3 := by
    conv => lhs; rw [hJointEq]
    rw [Nat.mul_mod]
  rw [hJointMod, hPowMod] at hModProd
  have hStartMatch : startExp = startExponent (removeFactors 3 vine) := by
    unfold startExponent
    rcases hStart with hS | hS
    · have hOddExp : (2 * greenCount + startExp) % 2 = 1 := by omega
      simp [hOddExp] at hModProd
      rcases hFactorMod with h1 | h2
      · exfalso
        omega
      · simp [h2]
        omega
    · have hEvenExp : (2 * greenCount + startExp) % 2 = 0 := by omega
      simp [hEvenExp] at hModProd
      rcases hFactorMod with h1 | h2
      · simp [h1]
        omega
      · exfalso
        omega
  refine ⟨?_, hGreen⟩
  unfold requiredJoint
  simp only
  rw [← hGreen, ← hStartMatch, Nat.mul_comm (removeFactors 3 vine)]
  omega

/-- **A pure self-graft exists only when the actual vine equals the vine required by the joint.**
If the joint of a self-graft is `17` modulo `24`, the vine reached from it is the required vine. -/
theorem selfGraft_vine_eq_requiredVine
    {greenCount startExp node joint vine : Nat}
    (hWalk : WalksTo (List.replicate greenCount SegmentStep.longStep) node joint)
    (hNode : node = 2 ^ startExp * vine + 1)
    (hJointRed : joint % 3 = 2)
    (hStart : startExp = 1 ∨ startExp = 2)
    (hVineOdd : vine % 2 = 1) (hVineThree : vine % 3 = 0) (hVinePos : vine ≠ 0) :
    vine = requiredVine joint := by
  have h := selfGraft_joint_eq_requiredJoint hWalk hNode hJointRed hStart hVinePos
  have hBack := requiredVine_requiredJoint hVineOdd hVineThree hVinePos
  rw [h.1, hBack]


/-! ## The modulo 65 family -/

/-- A red shoot preserves the node plus one, up to the factor `2/3`:
`3 * (next + 1) = 2 * (node + 1)`. -/
theorem redShoot_plus_one {node nextNode : Nat} (hRed : 3 * nextNode + 1 = 2 * node) :
    3 * (nextNode + 1) = 2 * (node + 1) := by
  omega

/-- A green shoot preserves the node minus one, up to the factor `4/3`:
`3 * next = 4 * node - 1`, written as `3 * next + 1 = 4 * node`. -/
theorem greenShoot_equation {node nextNode : Nat} (hGreen : 3 * nextNode + 1 = 4 * node) :
    3 * nextNode + 1 = 4 * node := hGreen

/-- If `scale * left ≡ scale * right (mod modulus)` and `scale` has an inverse modulo `modulus`,
then `left ≡ right (mod modulus)`. -/
theorem cancel_scale_mod {modulus scale inverse left right : Nat}
    (hInv : (scale * inverse) % modulus = 1)
    (hMod : (scale * left) % modulus = (scale * right) % modulus) :
    left % modulus = right % modulus := by
  have hL : (inverse * (scale * left)) % modulus = left % modulus := by
    rw [← Nat.mul_assoc, Nat.mul_comm inverse scale, Nat.mul_mod, hInv, Nat.one_mul, Nat.mod_mod]
  have hR : (inverse * (scale * right)) % modulus = right % modulus := by
    rw [← Nat.mul_assoc, Nat.mul_comm inverse scale, Nat.mul_mod, hInv, Nat.one_mul, Nat.mod_mod]
  have hMul : (inverse * (scale * left)) % modulus = (inverse * (scale * right)) % modulus := by
    rw [Nat.mul_mod, Nat.mul_mod, hMod]
    simp
  omega

/-- Four red shoots restore the node, modulo 65. -/
theorem redFour_modSixtyFive {n0 n1 n2 n3 n4 : Nat}
    (h1 : 3 * n1 + 1 = 2 * n0) (h2 : 3 * n2 + 1 = 2 * n1)
    (h3 : 3 * n3 + 1 = 2 * n2) (h4 : 3 * n4 + 1 = 2 * n3) :
    n4 % 65 = n0 % 65 := by
  have e1 := redShoot_plus_one h1
  have e2 := redShoot_plus_one h2
  have e3 := redShoot_plus_one h3
  have e4 := redShoot_plus_one h4
  have hChain : 81 * (n4 + 1) = 16 * (n0 + 1) := by
    have p4 : (3 : Nat) ^ 4 = 81 := rfl
    have q4 : (2 : Nat) ^ 4 = 16 := rfl
    calc 81 * (n4 + 1)
        = 27 * (3 * (n4 + 1)) := by omega
      _ = 27 * (2 * (n3 + 1)) := by rw [e4]
      _ = 18 * (3 * (n3 + 1)) := by omega
      _ = 18 * (2 * (n2 + 1)) := by rw [e3]
      _ = 12 * (3 * (n2 + 1)) := by omega
      _ = 12 * (2 * (n1 + 1)) := by rw [e2]
      _ = 8 * (3 * (n1 + 1)) := by omega
      _ = 8 * (2 * (n0 + 1)) := by rw [e1]
      _ = 16 * (n0 + 1) := by omega
  have hMod : (81 * (n4 + 1)) % 65 = (16 * (n0 + 1)) % 65 := by rw [hChain]
  have h81 : (81 : Nat) % 65 = 16 := by decide
  rw [Nat.mul_mod, h81] at hMod
  have hMod16 : (16 * (n4 + 1)) % 65 = (16 * (n0 + 1)) % 65 := by
    rw [Nat.mul_mod]
    exact hMod
  have hCancel := cancel_scale_mod (modulus := 65) (scale := 16) (inverse := 61)
    (left := n4 + 1) (right := n0 + 1) (by decide) hMod16
  omega


/-- A red run of length `4 * groups` restores the node, modulo 65. -/
theorem redRun_multiple_four_modSixtyFive :
    ∀ (groups node finish : Nat),
      WalksTo (List.replicate (4 * groups) SegmentStep.shortStep) node finish →
      finish % 65 = node % 65 := by
  intro groups
  induction groups with
  | zero =>
    intro node finish hWalk
    cases hWalk
    rfl
  | succ groups ih =>
    intro node finish hWalk
    have hSplit : 4 * (groups + 1) = 4 + 4 * groups := by omega
    rw [hSplit] at hWalk
    -- peel four red shoots
    rw [show 4 + 4 * groups = (((4 * groups).succ).succ).succ.succ from by omega] at hWalk
    simp only [List.replicate_succ] at hWalk
    cases hWalk with
    | redShoot h1 hRest1 =>
      cases hRest1 with
      | redShoot h2 hRest2 =>
        cases hRest2 with
        | redShoot h3 hRest3 =>
          cases hRest3 with
          | redShoot h4 hRest4 =>
            rename_i n1 n2 n3 n4
            have hFour := redFour_modSixtyFive h1 h2 h3 h4
            have hRest := ih n4 finish hRest4
            omega



/-- Twelve green shoots restore the node, modulo 65. -/
theorem greenTwelve_modSixtyFive {node joint : Nat}
    (hWalk : WalksTo (List.replicate 12 SegmentStep.longStep) node joint)
    (hNode : node ≥ 1) (hJoint : joint ≥ 1) :
    joint % 65 = node % 65 := by
  have hRel := greenRun_sub_one 12 node joint hWalk hNode hJoint
  have h3 : (3 : Nat) ^ 12 = 531441 := by decide
  have h4 : (4 : Nat) ^ 12 = 16777216 := by decide
  rw [h3, h4] at hRel
  omega


/-- A nonempty walk ends at a positive node. -/
theorem walksTo_finish_pos :
    ∀ (word : LimbWord) (node finish : Nat),
      WalksTo word node finish → word ≠ [] → finish ≥ 1 := by
  intro word
  induction word with
  | nil =>
    intro node finish _ hNonempty
    exact absurd rfl hNonempty
  | cons shoot rest ih =>
    intro node finish hWalk _
    cases shoot with
    | longStep =>
      cases hWalk with
      | greenShoot hGreen hRest =>
        cases rest with
        | nil =>
          cases hRest
          omega
        | cons next more =>
          exact ih _ finish hRest (by simp)
    | shortStep =>
      cases hWalk with
      | redShoot hRed hRest =>
        cases rest with
        | nil =>
          cases hRest
          omega
        | cons next more =>
          exact ih _ finish hRest (by simp)

/-- A green run of length `12 * groups` restores the node, modulo 65. -/
theorem greenRun_multiple_twelve_modSixtyFive :
    ∀ (groups node joint : Nat),
      WalksTo (List.replicate (12 * groups) SegmentStep.longStep) node joint →
      node ≥ 1 → joint ≥ 1 →
      joint % 65 = node % 65 := by
  intro groups
  induction groups with
  | zero =>
    intro node joint hWalk _ _
    cases hWalk
    rfl
  | succ groups ih =>
    intro node joint hWalk hNode hJoint
    have hSplit : 12 * (groups + 1) = 12 + 12 * groups := by omega
    rw [hSplit] at hWalk
    have hAppend : List.replicate (12 + 12 * groups) SegmentStep.longStep =
        List.replicate 12 SegmentStep.longStep ++ List.replicate (12 * groups) SegmentStep.longStep := by
      exact (List.replicate_append_replicate).symm
    rw [hAppend] at hWalk
    obtain ⟨middle, hFirst, hRest⟩ := WalksTo.split_append hWalk
    have hMiddlePos : middle ≥ 1 := by
      -- a green shoot cannot land on zero
      have hNonempty : List.replicate 12 SegmentStep.longStep ≠ [] := by decide
      exact walksTo_finish_pos _ node middle hFirst hNonempty
    have hTwelve := greenTwelve_modSixtyFive hFirst hNode hMiddlePos
    have hRestMod := ih middle joint hRest hMiddlePos hJoint
    omega


/-- Number of green shoots in a word. -/
def greenShootCount : LimbWord → Nat
  | [] => 0
  | SegmentStep.longStep :: rest => greenShootCount rest + 1
  | SegmentStep.shortStep :: rest => greenShootCount rest

/-- Every red run has length divisible by 4, including a final red run.
`pending` is the length of the red run currently being read, modulo 4. -/
def redRunsMultipleOfFourFrom : Nat → LimbWord → Prop
  | pending, [] => pending % 4 = 0
  | pending, SegmentStep.shortStep :: rest => redRunsMultipleOfFourFrom (pending + 1) rest
  | pending, SegmentStep.longStep :: rest => pending % 4 = 0 ∧ redRunsMultipleOfFourFrom 0 rest

/-- Every red run of the word has length divisible by 4. -/
def redRunsMultipleOfFour (word : LimbWord) : Prop := redRunsMultipleOfFourFrom 0 word


/-- A red shoot starts from a positive node. -/
theorem redShoot_start_pos {node nextNode : Nat} (hRed : 3 * nextNode + 1 = 2 * node) : node ≥ 1 := by
  omega

/-- Congruence modulo 65 passes through multiplication. -/
theorem mul_modSixtyFive_congr {left right factor : Nat} (h : left % 65 = right % 65) :
    (factor * left) % 65 = (factor * right) % 65 := by
  rw [Nat.mul_mod, Nat.mul_mod, h]
  simp

/-- Twelve greens contribute a factor 1 to both powers, modulo 65. -/
theorem three_pow_twelve_mul_modSixtyFive (groups extra : Nat) :
    3 ^ (12 * groups + extra) % 65 = 3 ^ extra % 65 := by
  induction groups with
  | zero => simp
  | succ groups ih =>
    have hSplit : 12 * (groups + 1) + extra = 12 + (12 * groups + extra) := by omega
    rw [hSplit, Nat.pow_add, Nat.mul_mod]
    have h12 : (3 : Nat) ^ 12 % 65 = 1 := by decide
    rw [h12, Nat.one_mul, Nat.mod_mod]
    exact ih

theorem four_pow_twelve_mul_modSixtyFive (groups extra : Nat) :
    4 ^ (12 * groups + extra) % 65 = 4 ^ extra % 65 := by
  induction groups with
  | zero => simp
  | succ groups ih =>
    have hSplit : 12 * (groups + 1) + extra = 12 + (12 * groups + extra) := by omega
    rw [hSplit, Nat.pow_add, Nat.mul_mod]
    have h12 : (4 : Nat) ^ 12 % 65 = 1 := by decide
    rw [h12, Nat.one_mul, Nat.mod_mod]
    exact ih


/-- Length of the initial red run. -/
def leadingRedCount : LimbWord → Nat
  | [] => 0
  | SegmentStep.shortStep :: rest => leadingRedCount rest + 1
  | SegmentStep.longStep :: _ => 0

/-- The word after its initial red run. -/
def dropLeadingReds : LimbWord → LimbWord
  | [] => []
  | SegmentStep.shortStep :: rest => dropLeadingReds rest
  | SegmentStep.longStep :: rest => SegmentStep.longStep :: rest

theorem leadingRed_split (word : LimbWord) :
    word = List.replicate (leadingRedCount word) SegmentStep.shortStep ++ dropLeadingReds word := by
  induction word with
  | nil => rfl
  | cons shoot rest ih =>
    cases shoot with
    | shortStep =>
      simp only [leadingRedCount, dropLeadingReds]
      rw [List.replicate_succ]
      exact congrArg (List.cons SegmentStep.shortStep) ih
    | longStep => rfl

theorem dropLeadingReds_starts_green_or_nil :
    ∀ word : LimbWord, dropLeadingReds word = [] ∨
      ∃ rest, dropLeadingReds word = SegmentStep.longStep :: rest := by
  intro word
  induction word with
  | nil => exact Or.inl rfl
  | cons shoot rest ih =>
    cases shoot with
    | shortStep => exact ih
    | longStep => exact Or.inr ⟨rest, rfl⟩

theorem dropLeadingReds_length_le : ∀ word : LimbWord, (dropLeadingReds word).length ≤ word.length := by
  intro word
  induction word with
  | nil => exact Nat.le_refl 0
  | cons shoot rest ih =>
    cases shoot with
    | shortStep =>
      simp only [dropLeadingReds, List.length_cons]
      omega
    | longStep => exact Nat.le_refl _

theorem dropLeadingReds_shorter {rest : LimbWord} :
    (dropLeadingReds (SegmentStep.shortStep :: rest)).length < (SegmentStep.shortStep :: rest).length := by
  have h := dropLeadingReds_length_le rest
  simp only [dropLeadingReds, List.length_cons]
  omega

/-- Dropping the initial red run keeps the green count. -/
theorem greenShootCount_dropLeadingReds : ∀ word : LimbWord,
    greenShootCount (dropLeadingReds word) = greenShootCount word := by
  intro word
  induction word with
  | nil => rfl
  | cons shoot rest ih =>
    cases shoot with
    | shortStep => exact ih
    | longStep => rfl

/-- The initial red run length is divisible by 4 when every red run is. -/
theorem leadingRedCount_multiple_four : ∀ (word : LimbWord) (pending : Nat),
    redRunsMultipleOfFourFrom pending word →
    (pending + leadingRedCount word) % 4 = 0 ∨
      (∃ rest, dropLeadingReds word = SegmentStep.longStep :: rest ∧
        (pending + leadingRedCount word) % 4 = 0) := by
  intro word
  induction word with
  | nil =>
    intro pending h
    left
    simp only [leadingRedCount, Nat.add_zero]
    exact h
  | cons shoot rest ih =>
    intro pending h
    cases shoot with
    | shortStep =>
      simp only [leadingRedCount, dropLeadingReds]
      simp only [redRunsMultipleOfFourFrom] at h
      have := ih (pending + 1) h
      cases this with
      | inl hLeft =>
        left
        have hEq : pending + (leadingRedCount rest + 1) = pending + 1 + leadingRedCount rest := by omega
        rw [hEq]
        exact hLeft
      | inr hRight =>
        right
        obtain ⟨tail, hTail, hMod⟩ := hRight
        refine ⟨tail, hTail, ?_⟩
        have hEq : pending + (leadingRedCount rest + 1) = pending + 1 + leadingRedCount rest := by omega
        rw [hEq]
        exact hMod
    | longStep =>
      right
      simp only [leadingRedCount, dropLeadingReds, Nat.add_zero]
      simp only [redRunsMultipleOfFourFrom] at h
      exact ⟨rest, rfl, h.1⟩


/-- After the initial red run, the rest of the word still has every red run divisible by 4. -/
theorem redRuns_dropLeadingReds_from : ∀ (word : LimbWord) (pending : Nat),
    redRunsMultipleOfFourFrom pending word →
    redRunsMultipleOfFour (dropLeadingReds word) := by
  intro word
  induction word with
  | nil =>
    intro pending _
    rfl
  | cons shoot rest ih =>
    intro pending h
    cases shoot with
    | shortStep =>
      simp only [dropLeadingReds]
      simp only [redRunsMultipleOfFourFrom] at h
      exact ih (pending + 1) h
    | longStep =>
      simp only [dropLeadingReds, redRunsMultipleOfFour]
      simp only [redRunsMultipleOfFourFrom] at h
      exact ⟨rfl, h.2⟩

theorem redRuns_dropLeadingReds (word : LimbWord)
    (h : redRunsMultipleOfFour word) :
    redRunsMultipleOfFour (dropLeadingReds word) :=
  redRuns_dropLeadingReds_from word 0 h

/-- The initial red run of a word whose red runs are all divisible by 4 has length divisible by 4. -/
theorem leadingRedCount_mod_four (word : LimbWord) (h : redRunsMultipleOfFour word) :
    leadingRedCount word % 4 = 0 := by
  have hLead := leadingRedCount_multiple_four word 0 h
  cases hLead with
  | inl hLeft => simpa using hLeft
  | inr hRight =>
    obtain ⟨_, _, hMod⟩ := hRight
    simpa using hMod



/-- A red run whose length is divisible by 4 restores the node, modulo 65. -/
theorem redRun_modSixtyFive_of_multiple_four {count node finish : Nat}
    (hCount : count % 4 = 0)
    (hWalk : WalksTo (List.replicate count SegmentStep.shortStep) node finish) :
    finish % 65 = node % 65 := by
  have hEq : count = 4 * (count / 4) := by omega
  rw [hEq] at hWalk
  exact redRun_multiple_four_modSixtyFive (count / 4) node finish hWalk

/-- If every red run has length divisible by 4, the greens alone determine the relation
between one less than the start and one less than the finish, modulo 65. -/
theorem redRuns_multiple_four_green_relation :
    ∀ (length : Nat) (word : LimbWord), word.length = length →
      ∀ (start finish : Nat),
        redRunsMultipleOfFour word →
        WalksTo word start finish →
        start ≥ 1 → finish ≥ 1 →
        (3 ^ greenShootCount word * (finish - 1)) % 65 =
          (4 ^ greenShootCount word * (start - 1)) % 65 := by
  intro length
  induction length using Nat.strongRecOn with
  | ind length ih =>
    intro word hLength start finish hRuns hWalk hStart hFinish
    cases word with
    | nil =>
      cases hWalk
      rfl
    | cons shoot rest =>
      cases shoot with
      | longStep =>
        cases hWalk with
        | greenShoot hGreen hRest =>
          rename_i nextNode
          have hNextPos : nextNode ≥ 1 := by omega
          have hStep := greenShoot_sub_one hGreen hStart hNextPos
          have hRestRuns : redRunsMultipleOfFour rest := by
            simp only [redRunsMultipleOfFour, redRunsMultipleOfFourFrom] at hRuns
            exact hRuns.2
          have hRestLen : rest.length < length := by
            simp only [List.length_cons] at hLength
            omega
          have hIH := ih rest.length hRestLen rest rfl nextNode finish hRestRuns hRest hNextPos hFinish
          have hCount : greenShootCount (SegmentStep.longStep :: rest) = greenShootCount rest + 1 := rfl
          rw [hCount, Nat.pow_succ, Nat.pow_succ]
          -- multiply the rest relation by 3 and the step by 4 ^ greenShootCount rest
          have hA : (3 ^ greenShootCount rest * 3 * (finish - 1)) % 65 =
              (3 * (3 ^ greenShootCount rest * (finish - 1))) % 65 := by
            congr 1
            rw [Nat.mul_comm (3 ^ greenShootCount rest) 3, Nat.mul_assoc]
          have hB : (3 * (3 ^ greenShootCount rest * (finish - 1))) % 65 =
              (3 * (4 ^ greenShootCount rest * (nextNode - 1))) % 65 :=
            mul_modSixtyFive_congr hIH
          have hC : 3 * (4 ^ greenShootCount rest * (nextNode - 1)) =
              4 ^ greenShootCount rest * (3 * (nextNode - 1)) := by
            simp [Nat.mul_left_comm]
          have hD : 4 ^ greenShootCount rest * (3 * (nextNode - 1)) =
              4 ^ greenShootCount rest * (4 * (start - 1)) := by rw [hStep]
          have hE : 4 ^ greenShootCount rest * (4 * (start - 1)) =
              4 ^ greenShootCount rest * 4 * (start - 1) := by rw [Nat.mul_assoc]
          rw [hA, hB, hC, hD, hE]
      | shortStep =>
        -- consume the initial red run
        let whole := SegmentStep.shortStep :: rest
        have hSplitWord := leadingRed_split whole
        have hRunsWhole : redRunsMultipleOfFour whole := hRuns
        have hLeadMod := leadingRedCount_mod_four whole hRunsWhole
        rw [show SegmentStep.shortStep :: rest = List.replicate (leadingRedCount whole) SegmentStep.shortStep ++ dropLeadingReds whole from hSplitWord] at hWalk
        obtain ⟨middle, hRedWalk, hRestWalk⟩ := WalksTo.split_append hWalk
        have hMiddleMod := redRun_modSixtyFive_of_multiple_four hLeadMod hRedWalk
        have hDropRuns := redRuns_dropLeadingReds whole hRunsWhole
        have hDropLen : (dropLeadingReds whole).length < length := by
          have hShort := dropLeadingReds_shorter (rest := rest)
          have hWhole : whole = SegmentStep.shortStep :: rest := rfl
          rw [hWhole]
          simp only [List.length_cons] at hLength hShort
          omega
        have hGreenSame := greenShootCount_dropLeadingReds whole
        -- positivity of the middle node: the initial red run is nonempty
        have hLeadPos : leadingRedCount whole ≥ 1 := by
          have hWhole : whole = SegmentStep.shortStep :: rest := rfl
          rw [hWhole]
          simp only [leadingRedCount]
          omega
        have hMiddlePos : middle ≥ 1 := by
          apply walksTo_finish_pos _ start middle hRedWalk
          intro hNil
          have hLen := congrArg List.length hNil
          simp only [List.length_replicate, List.length_nil] at hLen
          omega
        have hStartMod : middle % 65 = start % 65 := hMiddleMod
        have hStartPos : start ≥ 1 := hStart
        have hMinus : (middle - 1) % 65 = (start - 1) % 65 := by omega
        have hIH := ih (dropLeadingReds whole).length hDropLen (dropLeadingReds whole) rfl
          middle finish hDropRuns hRestWalk hMiddlePos hFinish
        have hWordCount : greenShootCount whole = greenShootCount (SegmentStep.shortStep :: rest) := rfl
        rw [← hWordCount, ← hGreenSame]
        have hScale : (4 ^ greenShootCount (dropLeadingReds whole) * (middle - 1)) % 65 =
            (4 ^ greenShootCount (dropLeadingReds whole) * (start - 1)) % 65 :=
          mul_modSixtyFive_congr hMinus
        rw [hIH, hScale]

/-- If the green count leaves 1 after division by 12, the word acts like one green shoot, modulo 65. -/
theorem one_green_relation_modSixtyFive {word : LimbWord} {start finish groups : Nat}
    (hRuns : redRunsMultipleOfFour word)
    (hGreens : greenShootCount word = 12 * groups + 1)
    (hWalk : WalksTo word start finish)
    (hStart : start ≥ 1) (hFinish : finish ≥ 1) :
    (3 * (finish - 1)) % 65 = (4 * (start - 1)) % 65 := by
  have hRel := redRuns_multiple_four_green_relation word.length word rfl start finish hRuns hWalk hStart hFinish
  rw [hGreens] at hRel
  have h3 := three_pow_twelve_mul_modSixtyFive groups 1
  have h4 := four_pow_twelve_mul_modSixtyFive groups 1
  simp only [Nat.pow_one] at h3 h4
  have hLeft : (3 ^ (12 * groups + 1) * (finish - 1)) % 65 = (3 * (finish - 1)) % 65 := by
    rw [Nat.mul_mod, h3, ← Nat.mul_mod]
  have hRight : (4 ^ (12 * groups + 1) * (start - 1)) % 65 = (4 * (start - 1)) % 65 := by
    rw [Nat.mul_mod, h4, ← Nat.mul_mod]
  rw [← hLeft, ← hRight]
  exact hRel

/-- The same relation without subtraction: `3 * finish + 1 ≡ 4 * start (mod 65)`. -/
theorem one_green_relation_plus_one {word : LimbWord} {start finish groups : Nat}
    (hRuns : redRunsMultipleOfFour word)
    (hGreens : greenShootCount word = 12 * groups + 1)
    (hWalk : WalksTo word start finish)
    (hStart : start ≥ 1) (hFinish : finish ≥ 1) :
    (3 * finish + 1) % 65 = (4 * start) % 65 := by
  have h := one_green_relation_modSixtyFive hRuns hGreens hWalk hStart hFinish
  omega

/-- Congruence modulo 65 implies congruence modulo 13 and modulo 5. -/
theorem mod_thirteen_of_mod_sixtyfive {left right : Nat} (h : left % 65 = right % 65) :
    left % 13 = right % 13 := by
  have hL : left % 13 = (left % 65) % 13 := by
    rw [Nat.mod_mod_of_dvd left (by decide : 13 ∣ 65)]
  have hR : right % 13 = (right % 65) % 13 := by
    rw [Nat.mod_mod_of_dvd right (by decide : 13 ∣ 65)]
  omega

theorem mod_five_of_mod_sixtyfive {left right : Nat} (h : left % 65 = right % 65) :
    left % 5 = right % 5 := by
  have hL : left % 5 = (left % 65) % 5 := by
    rw [Nat.mod_mod_of_dvd left (by decide : 5 ∣ 65)]
  have hR : right % 5 = (right % 65) % 5 := by
    rw [Nat.mod_mod_of_dvd right (by decide : 5 ∣ 65)]
  omega

/-- **Modulo 65 family, green start.** If every red run from the first green segment to the vine
has length divisible by 4, and the green count from the first green segment to the vine leaves 1
after division by 12, then the node feeding the first green segment cannot be `4 * vine + 1`. -/
theorem modSixtyFive_family_greenStart {word : LimbWord} {input vine groups : Nat}
    (hRuns : redRunsMultipleOfFour word)
    (hGreens : greenShootCount word = 12 * groups + 1)
    (hWalk : WalksTo word input vine)
    (hInput : input ≥ 1) (hVine : vine ≥ 1)
    (hGreenStart : input = 4 * vine + 1) : False := by
  have hRel := one_green_relation_plus_one hRuns hGreens hWalk hInput hVine
  rw [hGreenStart] at hRel
  have h13 := mod_thirteen_of_mod_sixtyfive hRel
  omega

/-- **Modulo 65 family, red start.** Under the same conditions on the part from the first green
segment to the vine, the node feeding the first green segment cannot be `2 * vine + 1`.
This covers both the neck and the collar. -/
theorem modSixtyFive_family_redStart {word : LimbWord} {input vine groups : Nat}
    (hRuns : redRunsMultipleOfFour word)
    (hGreens : greenShootCount word = 12 * groups + 1)
    (hWalk : WalksTo word input vine)
    (hInput : input ≥ 1) (hVine : vine ≥ 1)
    (hRedStart : input = 2 * vine + 1) : False := by
  have hRel := one_green_relation_plus_one hRuns hGreens hWalk hInput hVine
  rw [hRedStart] at hRel
  have h5 := mod_five_of_mod_sixtyfive hRel
  omega

/-- Every red run has length divisible by `period`, including a final red run. -/
def redRunsMultipleOfFrom (period : Nat) : Nat → LimbWord → Prop
  | pending, [] => pending % period = 0
  | pending, SegmentStep.shortStep :: rest => redRunsMultipleOfFrom period (pending + 1) rest
  | pending, SegmentStep.longStep :: rest => pending % period = 0 ∧ redRunsMultipleOfFrom period 0 rest

def redRunsMultipleOf (period : Nat) (word : LimbWord) : Prop := redRunsMultipleOfFrom period 0 word

/-- A red run multiplies one more than the node by `(2/3)` per shoot. -/
theorem redRun_plus_one :
    ∀ (count node finish : Nat),
      WalksTo (List.replicate count SegmentStep.shortStep) node finish →
      3 ^ count * (finish + 1) = 2 ^ count * (node + 1) := by
  intro count
  induction count with
  | zero =>
    intro node finish hWalk
    cases hWalk
    simp
  | succ count ih =>
    intro node finish hWalk
    obtain ⟨middle, hStep, hRest⟩ := walksTo_redRun_succ_split hWalk
    have hOne := redShoot_plus_one hStep
    have hRestEq := ih middle finish hRest
    rw [Nat.pow_succ, Nat.pow_succ]
    calc 3 ^ count * 3 * (finish + 1)
        = 3 * (3 ^ count * (finish + 1)) := by
          rw [Nat.mul_comm (3 ^ count) 3, Nat.mul_assoc]
      _ = 3 * (2 ^ count * (middle + 1)) := by rw [hRestEq]
      _ = 2 ^ count * (3 * (middle + 1)) := by simp [Nat.mul_left_comm]
      _ = 2 ^ count * (2 * (node + 1)) := by rw [hOne]
      _ = 2 ^ count * 2 * (node + 1) := by rw [Nat.mul_assoc]

/-- If two powers agree modulo `modulus`, so do their multiples. -/
theorem pow_mul_mod_eq (baseA baseB period groups modulus : Nat)
    (hMod : baseA ^ period % modulus = baseB ^ period % modulus) :
    baseA ^ (period * groups) % modulus = baseB ^ (period * groups) % modulus := by
  induction groups with
  | zero => simp
  | succ groups ih =>
    rw [Nat.mul_succ, Nat.pow_add, Nat.pow_add, Nat.mul_mod, Nat.mul_mod, ih, hMod, ← Nat.mul_mod, ← Nat.mul_mod]

/-- An odd modulus has an inverse for every power of 2. -/
theorem two_pow_inverse_mod_odd : ∀ (exponent modulus : Nat), modulus % 2 = 1 → modulus ≥ 2 →
    ∃ inverse, (2 ^ exponent * inverse) % modulus = 1 := by
  intro exponent
  induction exponent with
  | zero =>
    intro modulus _ hPos
    refine ⟨1, ?_⟩
    simp only [Nat.pow_zero, Nat.one_mul]
    exact Nat.mod_eq_of_lt (by omega)
  | succ exponent ih =>
    intro modulus hOdd hPos
    obtain ⟨inverse, hInv⟩ := ih modulus hOdd hPos
    -- inverse of 2 is (modulus+1)/2
    refine ⟨inverse * ((modulus + 1) / 2), ?_⟩
    have hTwo : (2 * ((modulus + 1) / 2)) % modulus = 1 := by
      have hEq : 2 * ((modulus + 1) / 2) = modulus + 1 := by omega
      rw [hEq, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
      exact Nat.mod_eq_of_lt (by omega)
    rw [Nat.pow_succ]
    have hAssoc : 2 ^ exponent * 2 * (inverse * ((modulus + 1) / 2)) =
        (2 ^ exponent * inverse) * (2 * ((modulus + 1) / 2)) := by
      simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    rw [hAssoc, Nat.mul_mod, hInv, hTwo]
    simp
    exact Nat.mod_eq_of_lt (by omega)

/-- If `3^count ≡ 2^count` modulo an odd modulus at least 2, a red run of that length restores the node. -/
theorem redRun_restores_mod {count modulus node finish : Nat}
    (hOdd : modulus % 2 = 1) (hMod : modulus ≥ 2)
    (hPow : 3 ^ count % modulus = 2 ^ count % modulus)
    (hWalk : WalksTo (List.replicate count SegmentStep.shortStep) node finish) :
    finish % modulus = node % modulus := by
  have hEq := redRun_plus_one count node finish hWalk
  have hModEq : (3 ^ count * (finish + 1)) % modulus = (2 ^ count * (node + 1)) % modulus := by rw [hEq]
  have hLeft : (3 ^ count * (finish + 1)) % modulus = (2 ^ count * (finish + 1)) % modulus := by
    rw [Nat.mul_mod, hPow, ← Nat.mul_mod]
  obtain ⟨inverse, hInv⟩ := two_pow_inverse_mod_odd count modulus hOdd hMod
  have hCancel : (finish + 1) % modulus = (node + 1) % modulus :=
    cancel_scale_mod hInv (by rw [← hLeft]; exact hModEq)
  have hShiftF : finish % modulus = (finish + 1 + (modulus - 1)) % modulus := by
    have : finish + 1 + (modulus - 1) = finish + modulus := by omega
    rw [this, Nat.add_mod_right]
  have hShiftN : node % modulus = (node + 1 + (modulus - 1)) % modulus := by
    have : node + 1 + (modulus - 1) = node + modulus := by omega
    rw [this, Nat.add_mod_right]
  rw [hShiftF, hShiftN, Nat.add_mod (finish + 1), Nat.add_mod (node + 1), hCancel]

/-- `3^period - 2^period` is odd when the period is positive. -/
theorem three_pow_sub_two_pow_odd {period : Nat} (hPeriod : period ≥ 1) : (3 ^ period - 2 ^ period) % 2 = 1 := by
  have h3 := three_pow_mod_two period
  have h2 := two_pow_mod_two_of_pos hPeriod
  have hLe : 2 ^ period ≤ 3 ^ period := Nat.pow_le_pow_left (by decide) period
  omega

/-- A divisor of `3^period - 2^period` is odd. -/
theorem divisor_of_three_pow_sub_two_pow_odd {modulus period : Nat} (hPeriod : period ≥ 1)
    (hDvd : modulus ∣ 3 ^ period - 2 ^ period) : modulus % 2 = 1 := by
  obtain ⟨factor, hFactor⟩ := hDvd
  have hOdd := three_pow_sub_two_pow_odd hPeriod
  rw [hFactor] at hOdd
  cases Nat.mod_two_eq_zero_or_one modulus with
  | inl hEven =>
    rw [Nat.mul_mod, hEven] at hOdd
    simp at hOdd
  | inr hOddMod => exact hOddMod

/-- If `modulus` divides `3^period - 2^period`, then `3^period ≡ 2^period (mod modulus)`. -/
theorem pow_mod_eq_of_dvd_sub {modulus period : Nat}
    (hDvd : modulus ∣ 3 ^ period - 2 ^ period) :
    3 ^ period % modulus = 2 ^ period % modulus := by
  have hLe : 2 ^ period ≤ 3 ^ period := Nat.pow_le_pow_left (by decide) period
  obtain ⟨factor, hFactor⟩ := hDvd
  have hSum : 3 ^ period = 2 ^ period + modulus * factor := by omega
  rw [hSum, Nat.add_mul_mod_self_left]

/-- The pending red count plus the initial red run is divisible by the period, when the run ends
or when it is followed by a green shoot. In either case the initial red run length is covered. -/
theorem leadingRedCount_pending_mod : ∀ (period : Nat) (word : LimbWord) (pending : Nat),
    redRunsMultipleOfFrom period pending word →
    (pending + leadingRedCount word) % period = 0 := by
  intro period word
  induction word with
  | nil =>
    intro pending h
    simp only [leadingRedCount, Nat.add_zero]
    exact h
  | cons shoot rest ih =>
    intro pending h
    cases shoot with
    | shortStep =>
      simp only [leadingRedCount]
      simp only [redRunsMultipleOfFrom] at h
      have hRest := ih (pending + 1) h
      have hEq : pending + (leadingRedCount rest + 1) = pending + 1 + leadingRedCount rest := by omega
      rw [hEq]
      exact hRest
    | longStep =>
      simp only [leadingRedCount, Nat.add_zero]
      simp only [redRunsMultipleOfFrom] at h
      exact h.1

theorem leadingRedCount_mod_period (period : Nat) (word : LimbWord)
    (h : redRunsMultipleOf period word) : leadingRedCount word % period = 0 := by
  have hPending := leadingRedCount_pending_mod period word 0 h
  simpa using hPending

theorem redRuns_dropLeadingReds_from_period : ∀ (period : Nat) (word : LimbWord) (pending : Nat),
    redRunsMultipleOfFrom period pending word →
    redRunsMultipleOf period (dropLeadingReds word) := by
  intro period word
  induction word with
  | nil =>
    intro pending _
    rfl
  | cons shoot rest ih =>
    intro pending h
    cases shoot with
    | shortStep =>
      simp only [dropLeadingReds]
      simp only [redRunsMultipleOfFrom] at h
      exact ih (pending + 1) h
    | longStep =>
      simp only [dropLeadingReds, redRunsMultipleOf]
      simp only [redRunsMultipleOfFrom] at h
      exact ⟨Nat.zero_mod period, h.2⟩

theorem redRuns_dropLeadingReds_period (period : Nat) (word : LimbWord)
    (h : redRunsMultipleOf period word) :
    redRunsMultipleOf period (dropLeadingReds word) :=
  redRuns_dropLeadingReds_from_period period word 0 h

/-- A red run whose length is divisible by the period restores the node, modulo a divisor of
`3^period - 2^period` that is at least 2. -/
theorem redRun_restores_mod_of_multiple {period count modulus node finish : Nat}
    (hPeriod : period ≥ 1) (hMod : modulus ≥ 2)
    (hDvd : modulus ∣ 3 ^ period - 2 ^ period)
    (hCount : count % period = 0)
    (hWalk : WalksTo (List.replicate count SegmentStep.shortStep) node finish) :
    finish % modulus = node % modulus := by
  have hOdd := divisor_of_three_pow_sub_two_pow_odd hPeriod hDvd
  have hBase := pow_mod_eq_of_dvd_sub hDvd
  have hCountEq : count = period * (count / period) := by
    have := Nat.div_add_mod count period
    omega
  have hPow : 3 ^ count % modulus = 2 ^ count % modulus := by
    rw [hCountEq]
    exact pow_mul_mod_eq 3 2 period (count / period) modulus hBase
  exact redRun_restores_mod hOdd hMod hPow hWalk

theorem mul_mod_congr_general {modulus left right factor : Nat} (h : left % modulus = right % modulus) :
    (factor * left) % modulus = (factor * right) % modulus := by
  rw [Nat.mul_mod, Nat.mul_mod, h]
  simp

/-- If every red run has length divisible by the period, the greens alone determine the relation
between one less than the start and one less than the finish, modulo a divisor of `3^period - 2^period`. -/
theorem redRuns_multiple_green_relation_mod :
    ∀ (length : Nat) (word : LimbWord), word.length = length →
      ∀ (period modulus start finish : Nat),
        period ≥ 1 → modulus ≥ 2 →
        modulus ∣ 3 ^ period - 2 ^ period →
        redRunsMultipleOf period word →
        WalksTo word start finish →
        start ≥ 1 → finish ≥ 1 →
        (3 ^ greenShootCount word * (finish - 1)) % modulus =
          (4 ^ greenShootCount word * (start - 1)) % modulus := by
  intro length
  induction length using Nat.strongRecOn with
  | ind length ih =>
    intro word hLength period modulus start finish hPeriod hMod hDvd hRuns hWalk hStart hFinish
    cases word with
    | nil =>
      cases hWalk
      rfl
    | cons shoot rest =>
      cases shoot with
      | longStep =>
        cases hWalk with
        | greenShoot hGreen hRest =>
          rename_i nextNode
          have hNextPos : nextNode ≥ 1 := by omega
          have hStep := greenShoot_sub_one hGreen hStart hNextPos
          have hRestRuns : redRunsMultipleOf period rest := by
            simp only [redRunsMultipleOf, redRunsMultipleOfFrom] at hRuns
            exact hRuns.2
          have hRestLen : rest.length < length := by
            simp only [List.length_cons] at hLength
            omega
          have hIH := ih rest.length hRestLen rest rfl period modulus nextNode finish
            hPeriod hMod hDvd hRestRuns hRest hNextPos hFinish
          have hCount : greenShootCount (SegmentStep.longStep :: rest) = greenShootCount rest + 1 := rfl
          rw [hCount, Nat.pow_succ, Nat.pow_succ]
          have hA : (3 ^ greenShootCount rest * 3 * (finish - 1)) % modulus =
              (3 * (3 ^ greenShootCount rest * (finish - 1))) % modulus := by
            congr 1
            rw [Nat.mul_comm (3 ^ greenShootCount rest) 3, Nat.mul_assoc]
          have hB : (3 * (3 ^ greenShootCount rest * (finish - 1))) % modulus =
              (3 * (4 ^ greenShootCount rest * (nextNode - 1))) % modulus :=
            mul_mod_congr_general hIH
          have hC : 3 * (4 ^ greenShootCount rest * (nextNode - 1)) =
              4 ^ greenShootCount rest * (3 * (nextNode - 1)) := by
            simp [Nat.mul_left_comm]
          have hD : 4 ^ greenShootCount rest * (3 * (nextNode - 1)) =
              4 ^ greenShootCount rest * (4 * (start - 1)) := by rw [hStep]
          have hE : 4 ^ greenShootCount rest * (4 * (start - 1)) =
              4 ^ greenShootCount rest * 4 * (start - 1) := by rw [Nat.mul_assoc]
          rw [hA, hB, hC, hD, hE]
      | shortStep =>
        let whole := SegmentStep.shortStep :: rest
        have hSplitWord := leadingRed_split whole
        have hRunsWhole : redRunsMultipleOf period whole := hRuns
        have hLeadMod := leadingRedCount_mod_period period whole hRunsWhole
        rw [show SegmentStep.shortStep :: rest = List.replicate (leadingRedCount whole) SegmentStep.shortStep ++ dropLeadingReds whole from hSplitWord] at hWalk
        obtain ⟨middle, hRedWalk, hRestWalk⟩ := WalksTo.split_append hWalk
        have hMiddleMod := redRun_restores_mod_of_multiple hPeriod hMod hDvd hLeadMod hRedWalk
        have hDropRuns := redRuns_dropLeadingReds_period period whole hRunsWhole
        have hDropLen : (dropLeadingReds whole).length < length := by
          have hShort := dropLeadingReds_shorter (rest := rest)
          have hWhole : whole = SegmentStep.shortStep :: rest := rfl
          rw [hWhole]
          simp only [List.length_cons] at hLength hShort
          omega
        have hGreenSame := greenShootCount_dropLeadingReds whole
        have hLeadPos : leadingRedCount whole ≥ 1 := by
          have hWhole : whole = SegmentStep.shortStep :: rest := rfl
          rw [hWhole]
          simp only [leadingRedCount]
          omega
        have hMiddlePos : middle ≥ 1 := by
          apply walksTo_finish_pos _ start middle hRedWalk
          intro hNil
          have hLen := congrArg List.length hNil
          simp only [List.length_replicate, List.length_nil] at hLen
          omega
        have hMinus : (middle - 1) % modulus = (start - 1) % modulus := by
          have hStartMod : middle % modulus = start % modulus := hMiddleMod
          have hShiftM : (middle - 1) % modulus = (middle + (modulus - 1)) % modulus := by
            have : middle + (modulus - 1) = middle - 1 + modulus := by omega
            rw [this, Nat.add_mod_right]
          have hShiftS : (start - 1) % modulus = (start + (modulus - 1)) % modulus := by
            have : start + (modulus - 1) = start - 1 + modulus := by omega
            rw [this, Nat.add_mod_right]
          rw [hShiftM, hShiftS, Nat.add_mod middle, Nat.add_mod start, hStartMod]
        have hIH := ih (dropLeadingReds whole).length hDropLen (dropLeadingReds whole) rfl
          period modulus middle finish hPeriod hMod hDvd hDropRuns hRestWalk hMiddlePos hFinish
        have hWordCount : greenShootCount whole = greenShootCount (SegmentStep.shortStep :: rest) := rfl
        rw [← hWordCount, ← hGreenSame]
        have hScale : (4 ^ greenShootCount (dropLeadingReds whole) * (middle - 1)) % modulus =
            (4 ^ greenShootCount (dropLeadingReds whole) * (start - 1)) % modulus :=
          mul_mod_congr_general hMinus
        rw [hIH, hScale]

/-- A divisor of `3^period - 2^period` is not divisible by 3, when the period is positive. -/
theorem three_not_dvd_divisor_of_difference {modulus period : Nat} (hPeriod : period ≥ 1)
    (hDvd : modulus ∣ 3 ^ period - 2 ^ period) : modulus % 3 ≠ 0 := by
  intro hThree
  have hDiff : 3 ∣ 3 ^ period - 2 ^ period := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hThree) hDvd
  have hPow : 3 ∣ 3 ^ period := by
    obtain ⟨p, hp⟩ : ∃ p, period = p + 1 := ⟨period - 1, by omega⟩
    rw [hp, Nat.pow_succ]
    exact ⟨3 ^ p, Nat.mul_comm _ _⟩
  have hLe : 2 ^ period ≤ 3 ^ period := Nat.pow_le_pow_left (by decide) period
  have hTwo : 3 ∣ 2 ^ period := by
    obtain ⟨a, ha⟩ := hDiff
    obtain ⟨b, hb⟩ := hPow
    have hba : a ≤ b := by
      have hDiffLe : 3 ^ period - 2 ^ period ≤ 3 ^ period := Nat.sub_le _ _
      rw [ha, hb] at hDiffLe
      exact Nat.le_of_mul_le_mul_left hDiffLe (by decide)
    refine ⟨b - a, ?_⟩
    have hSub : 2 ^ period = 3 ^ period - (3 ^ period - 2 ^ period) := by omega
    rw [hSub, ha, hb, ← Nat.mul_sub_left_distrib]
  exact three_not_dvd_two_pow period hTwo

/-- A modulus at least 2 that is not divisible by 3 does not divide a power of 3. -/
theorem not_dvd_three_pow_of_mod_three {modulus exponent : Nat}
    (hMod : modulus ≥ 2) (hThree : modulus % 3 ≠ 0) : ¬ modulus ∣ 3 ^ exponent := by
  intro hDvd
  have hCop : Nat.Coprime modulus 3 := coprime_three_of_not_dvd hThree
  have hCopPow : Nat.Coprime modulus (3 ^ exponent) := hCop.pow_right exponent
  have hOne : modulus = 1 := Nat.Coprime.eq_one_of_dvd hCopPow hDvd
  omega

/-- If the left number is at least the right and  divides their difference, they agree modulo . -/
theorem mod_eq_of_dvd_sub_of_le {modulus left right : Nat} (hLe : right ≤ left)
    (h : modulus ∣ left - right) : left % modulus = right % modulus := by
  obtain ⟨factor, hFactor⟩ := h
  have hSum : left = right + modulus * factor := by omega
  rw [hSum, Nat.add_mul_mod_self_left]

/-- **All-primes test.** Count from the node feeding the first green segment to the vine.
If `period ≥ 1` divides every red run length, and some `modulus ≥ 2` divides both
`3^period - 2^period` and the difference between `2^startExponent * 4^greenCount` and `3^greenCount`,
then the start cannot be `2^startExponent * vine + 1`.
For a green start use `startExponent = 2`; for a red start, neck or collar, use `startExponent = 1`. -/
theorem allPrimes_test_sealed {word : LimbWord} {period modulus startExponent input vine : Nat}
    (hPeriod : period ≥ 1) (hMod : modulus ≥ 2)
    (hDvdRed : modulus ∣ 3 ^ period - 2 ^ period)
    (hDvdDen : (3 ^ greenShootCount word ≤ 2 ^ startExponent * 4 ^ greenShootCount word ∧
        modulus ∣ 2 ^ startExponent * 4 ^ greenShootCount word - 3 ^ greenShootCount word) ∨
      (2 ^ startExponent * 4 ^ greenShootCount word ≤ 3 ^ greenShootCount word ∧
        modulus ∣ 3 ^ greenShootCount word - 2 ^ startExponent * 4 ^ greenShootCount word))
    (hRuns : redRunsMultipleOf period word)
    (hWalk : WalksTo word input vine)
    (hInput : input ≥ 1) (hVine : vine ≥ 1)
    (hStart : input = 2 ^ startExponent * vine + 1) : False := by
  have hRel := redRuns_multiple_green_relation_mod word.length word rfl period modulus input vine
    hPeriod hMod hDvdRed hRuns hWalk hInput hVine
  have hInputSub : input - 1 = 2 ^ startExponent * vine := by omega
  rw [hInputSub] at hRel
  have hDen : 2 ^ startExponent * 4 ^ greenShootCount word % modulus = 3 ^ greenShootCount word % modulus := by
    cases hDvdDen with
    | inl hLeft => exact mod_eq_of_dvd_sub_of_le hLeft.1 hLeft.2
    | inr hRight => exact (mod_eq_of_dvd_sub_of_le hRight.1 hRight.2).symm
  -- 3^g * (vine - 1) ≡ 4^g * 2^e * vine, and 4^g * 2^e ≡ 3^g
  have hScaled : (4 ^ greenShootCount word * (2 ^ startExponent * vine)) % modulus =
      (3 ^ greenShootCount word * vine) % modulus := by
    have hAssoc : 4 ^ greenShootCount word * (2 ^ startExponent * vine) =
        (2 ^ startExponent * 4 ^ greenShootCount word) * vine := by
      simp [Nat.mul_assoc, Nat.mul_comm]
    rw [hAssoc, Nat.mul_mod, hDen, ← Nat.mul_mod]
  -- compare with relation
  have hEq : (3 ^ greenShootCount word * (vine - 1)) % modulus =
      (3 ^ greenShootCount word * vine) % modulus := by
    rw [hRel, hScaled]
  have hExpand : 3 ^ greenShootCount word * vine =
      3 ^ greenShootCount word * (vine - 1) + 3 ^ greenShootCount word := by
    have : vine = (vine - 1) + 1 := by omega
    calc 3 ^ greenShootCount word * vine
        = 3 ^ greenShootCount word * ((vine - 1) + 1) := by rw [← this]
      _ = 3 ^ greenShootCount word * (vine - 1) + 3 ^ greenShootCount word := by rw [Nat.mul_add, Nat.mul_one]
  rw [hExpand, Nat.add_mod] at hEq
  have hZero : 3 ^ greenShootCount word % modulus = 0 := by
    have hSumMod := Nat.add_mod (3 ^ greenShootCount word * (vine - 1)) (3 ^ greenShootCount word) modulus
    have hA := Nat.mod_lt (3 ^ greenShootCount word * (vine - 1)) (show 0 < modulus by omega)
    have hB := Nat.mod_lt (3 ^ greenShootCount word) (show 0 < modulus by omega)
    by_cases hSmall : (3 ^ greenShootCount word * (vine - 1)) % modulus + 3 ^ greenShootCount word % modulus < modulus
    · rw [Nat.mod_eq_of_lt hSmall] at hEq
      omega
    · have hWrap : ((3 ^ greenShootCount word * (vine - 1)) % modulus + 3 ^ greenShootCount word % modulus) % modulus =
          (3 ^ greenShootCount word * (vine - 1)) % modulus + 3 ^ greenShootCount word % modulus - modulus := by
        rw [Nat.mod_eq_sub_mod (by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hWrap] at hEq
      omega
  have hThree := three_not_dvd_divisor_of_difference hPeriod hDvdRed
  exact not_dvd_three_pow_of_mod_three hMod hThree (Nat.dvd_of_mod_eq_zero hZero)

/-! ## Published size bound: the first odd row, and reading from the two ends

The published bounds enter only as explicit hypotheses: every node of a hypothetical
self-graft is smaller than the spacing between consecutive odd inputs that carry the same
tail to a vine, and smaller than the moduli fixed by a beginning portion and an end portion.
No outside result is declared as an axiom.
-/

/-- Walking a word and then one more shoot. -/
theorem walksTo_append_shoot :
    ∀ (word : LimbWord) (shoot : SegmentStep) (start finish : Nat),
      WalksTo (word ++ [shoot]) start finish →
      ∃ middle, WalksTo word start middle ∧ WalksTo [shoot] middle finish := by
  intro word
  induction word with
  | nil =>
    intro shoot start finish hWalk
    exact ⟨start, WalksTo.stay start, hWalk⟩
  | cons head rest ih =>
    intro shoot start finish hWalk
    simp only [List.cons_append] at hWalk
    cases hWalk with
    | greenShoot hStep hRest =>
      obtain ⟨middle, hLeft, hRight⟩ := ih shoot _ _ hRest
      exact ⟨middle, WalksTo.greenShoot hStep hLeft, hRight⟩
    | redShoot hStep hRest =>
      obtain ⟨middle, hLeft, hRight⟩ := ih shoot _ _ hRest
      exact ⟨middle, WalksTo.redShoot hStep hLeft, hRight⟩

/-- Appending one green shoot to a walk. -/
theorem walksTo_append_green :
    ∀ (word : LimbWord) (start middle finish : Nat),
      WalksTo word start middle → 3 * finish + 1 = 4 * middle →
      WalksTo (word ++ [SegmentStep.longStep]) start finish := by
  intro word
  induction word with
  | nil =>
    intro start middle finish hWalk hStep
    cases hWalk
    exact WalksTo.greenShoot hStep (WalksTo.stay _)
  | cons head rest ih =>
    intro start middle finish hWalk hStep
    cases hWalk with
    | greenShoot hFirst hRest => exact WalksTo.greenShoot hFirst (ih _ _ _ hRest hStep)
    | redShoot hFirst hRest => exact WalksTo.redShoot hFirst (ih _ _ _ hRest hStep)

/-- Appending one red shoot to a walk. -/
theorem walksTo_append_red :
    ∀ (word : LimbWord) (start middle finish : Nat),
      WalksTo word start middle → 3 * finish + 1 = 2 * middle →
      WalksTo (word ++ [SegmentStep.shortStep]) start finish := by
  intro word
  induction word with
  | nil =>
    intro start middle finish hWalk hStep
    cases hWalk
    exact WalksTo.redShoot hStep (WalksTo.stay _)
  | cons head rest ih =>
    intro start middle finish hWalk hStep
    cases hWalk with
    | greenShoot hFirst hRest => exact WalksTo.greenShoot hFirst (ih _ _ _ hRest hStep)
    | redShoot hFirst hRest => exact WalksTo.redShoot hFirst (ih _ _ _ hRest hStep)

/-- Walking a word and then a further word. -/
theorem walksTo_append :
    ∀ (first : LimbWord) (second : LimbWord) (start finish : Nat),
      WalksTo (first ++ second) start finish →
      ∃ middle, WalksTo first start middle ∧ WalksTo second middle finish := by
  intro first
  induction first with
  | nil =>
    intro second start finish hWalk
    exact ⟨start, WalksTo.stay start, hWalk⟩
  | cons head rest ih =>
    intro second start finish hWalk
    simp only [List.cons_append] at hWalk
    cases hWalk with
    | greenShoot hStep hRest =>
      obtain ⟨middle, hLeft, hRight⟩ := ih second _ _ hRest
      exact ⟨middle, WalksTo.greenShoot hStep hLeft, hRight⟩
    | redShoot hStep hRest =>
      obtain ⟨middle, hLeft, hRight⟩ := ih second _ _ hRest
      exact ⟨middle, WalksTo.redShoot hStep hLeft, hRight⟩

/-- A power of three and a power of two are coprime. -/
theorem three_pow_coprime_two_pow (left right : Nat) : Nat.Coprime (3 ^ left) (2 ^ right) :=
  Nat.Coprime.pow left right (by decide)

/-- If a power of three divides four times a number, it divides the number. -/
theorem three_pow_dvd_of_dvd_four_mul {exponent value : Nat}
    (h : 3 ^ exponent ∣ 4 * value) : 3 ^ exponent ∣ value := by
  have h4 : (4 : Nat) = 2 ^ 2 := rfl
  rw [h4] at h
  exact (three_pow_coprime_two_pow exponent 2).dvd_of_dvd_mul_left h

/-- If a power of three divides twice a number, it divides the number. -/
theorem three_pow_dvd_of_dvd_two_mul' {exponent value : Nat}
    (h : 3 ^ exponent ∣ 2 * value) : 3 ^ exponent ∣ value := by
  have h2 : (2 : Nat) = 2 ^ 1 := rfl
  rw [h2] at h
  exact (three_pow_coprime_two_pow exponent 1).dvd_of_dvd_mul_left h

/-- If a power of two divides a power of three times a number, it divides the number. -/
theorem two_pow_dvd_of_dvd_three_pow_mul {exponent power value : Nat}
    (h : 2 ^ exponent ∣ 3 ^ power * value) : 2 ^ exponent ∣ value :=
  ((three_pow_coprime_two_pow power exponent).symm).dvd_of_dvd_mul_left h

/-- **A word fixes its starting node modulo three to the word length.**
Two walks along the same word start from nodes whose difference is divisible by `3^length`. -/
theorem same_word_starts_congruent :
    ∀ (word : LimbWord) (firstStart secondStart firstFinish secondFinish : Nat),
      WalksTo word firstStart firstFinish →
      WalksTo word secondStart secondFinish →
      (3 : Int) ^ word.length ∣ (firstStart : Int) - secondStart := by
  intro word
  induction word with
  | nil =>
    intro firstStart secondStart firstFinish secondFinish hFirst hSecond
    cases hFirst
    cases hSecond
    simp
  | cons shoot rest ih =>
    intro firstStart secondStart firstFinish secondFinish hFirst hSecond
    simp only [List.length_cons]
    cases hFirst with
    | greenShoot hFirstStep hFirstRest =>
      cases hSecond with
      | greenShoot hSecondStep hSecondRest =>
        rename_i firstNext secondNext
        have ihRest := ih firstNext secondNext firstFinish secondFinish hFirstRest hSecondRest
        have hDiff : (4 : Int) * ((firstStart : Int) - secondStart) =
            3 * ((firstNext : Int) - secondNext) := by
          have h1 : (3 : Int) * firstNext + 1 = 4 * firstStart := by exact_mod_cast hFirstStep
          have h2 : (3 : Int) * secondNext + 1 = 4 * secondStart := by exact_mod_cast hSecondStep
          omega
        have hDvd : (3 : Int) ^ (rest.length + 1) ∣ 4 * ((firstStart : Int) - secondStart) := by
          rw [hDiff, Int.pow_succ, Int.mul_comm ((3 : Int) ^ rest.length) 3]
          exact Int.mul_dvd_mul (Int.dvd_refl 3) ihRest
        have hNat : 3 ^ (rest.length + 1) ∣ 4 * ((firstStart : Int) - secondStart).natAbs := by
          have h := Int.natAbs_dvd_natAbs.mpr hDvd
          simpa [Int.natAbs_mul, Int.natAbs_pow] using h
        have hDiv := three_pow_dvd_of_dvd_four_mul hNat
        have hCast : ((3 ^ (rest.length + 1) : Nat) : Int) ∣
            ((((firstStart : Int) - secondStart).natAbs : Nat) : Int) := Int.ofNat_dvd.mpr hDiv
        exact Int.dvd_trans hCast (Int.natAbs_dvd.mpr (Int.dvd_refl _))
    | redShoot hFirstStep hFirstRest =>
      cases hSecond with
      | redShoot hSecondStep hSecondRest =>
        rename_i firstNext secondNext
        have ihRest := ih firstNext secondNext firstFinish secondFinish hFirstRest hSecondRest
        have hDiff : (2 : Int) * ((firstStart : Int) - secondStart) =
            3 * ((firstNext : Int) - secondNext) := by
          have h1 : (3 : Int) * firstNext + 1 = 2 * firstStart := by exact_mod_cast hFirstStep
          have h2 : (3 : Int) * secondNext + 1 = 2 * secondStart := by exact_mod_cast hSecondStep
          omega
        have hDvd : (3 : Int) ^ (rest.length + 1) ∣ 2 * ((firstStart : Int) - secondStart) := by
          rw [hDiff, Int.pow_succ, Int.mul_comm ((3 : Int) ^ rest.length) 3]
          exact Int.mul_dvd_mul (Int.dvd_refl 3) ihRest
        have hNat : 3 ^ (rest.length + 1) ∣ 2 * ((firstStart : Int) - secondStart).natAbs := by
          have h := Int.natAbs_dvd_natAbs.mpr hDvd
          simpa [Int.natAbs_mul, Int.natAbs_pow] using h
        have hDiv := three_pow_dvd_of_dvd_two_mul' hNat
        have hCast : ((3 ^ (rest.length + 1) : Nat) : Int) ∣
            ((((firstStart : Int) - secondStart).natAbs : Nat) : Int) := Int.ofNat_dvd.mpr hDiv
        exact Int.dvd_trans hCast (Int.natAbs_dvd.mpr (Int.dvd_refl _))

/-- **A word fixes its finishing node modulo two to one more than its doublings,**
when the starting nodes are odd. Two walks along the same word from odd nodes finish at nodes
whose difference is divisible by `2^(doublings + 1)`. -/
theorem same_word_odd_starts_finishes_congruent
    (word : LimbWord) (firstStart secondStart firstFinish secondFinish : Nat)
    (hFirst : WalksTo word firstStart firstFinish)
    (hSecond : WalksTo word secondStart secondFinish)
    (hFirstOdd : firstStart % 2 = 1) (hSecondOdd : secondStart % 2 = 1) :
    (2 : Int) ^ (totalDoublings word + 1) ∣ (firstFinish : Int) - secondFinish := by
  have h1 := walksTo_offset_equation_int hFirst
  have h2 := walksTo_offset_equation_int hSecond
  -- division * (firstFinish - secondFinish) = growth * (firstStart - secondStart)
  have hEq : (pathDivision word : Int) * ((firstFinish : Int) - secondFinish) =
      (shootGrowth word : Int) * ((firstStart : Int) - secondStart) := by
    rw [Int.mul_sub, Int.mul_sub]
    omega
  have hEven : (2 : Int) ∣ (firstStart : Int) - secondStart := by omega
  obtain ⟨half, hHalf⟩ := hEven
  have hGrowth : (shootGrowth word : Int) = (2 : Int) ^ totalDoublings word := by
    rw [shootGrowth_eq_power]
    push_cast
    rfl
  have hDvd : (2 : Int) ^ (totalDoublings word + 1) ∣
      (pathDivision word : Int) * ((firstFinish : Int) - secondFinish) := by
    refine ⟨half, ?_⟩
    rw [hEq, hGrowth, hHalf, Int.pow_succ]
    simp [Int.mul_assoc, Int.mul_comm]
  have hNat : 2 ^ (totalDoublings word + 1) ∣
      pathDivision word * ((firstFinish : Int) - secondFinish).natAbs := by
    have h := Int.natAbs_dvd_natAbs.mpr hDvd
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h
  have hDiv3 : pathDivision word = 3 ^ word.length := rfl
  rw [hDiv3] at hNat
  have hDiv := two_pow_dvd_of_dvd_three_pow_mul hNat
  have hCast : ((2 ^ (totalDoublings word + 1) : Nat) : Int) ∣
      ((((firstFinish : Int) - secondFinish).natAbs : Nat) : Int) := Int.ofNat_dvd.mpr hDiv
  exact Int.dvd_trans hCast (Int.natAbs_dvd.mpr (Int.dvd_refl _))

/-- If a nonzero multiple of `3^k` is divisible by `3^(k+1)`, the multiplier is divisible by three. -/
theorem three_dvd_of_three_pow_succ_dvd_mul {exponent factor : Nat}
    (h : 3 ^ (exponent + 1) ∣ 3 ^ exponent * factor) : 3 ∣ factor := by
  obtain ⟨quotient, hQuot⟩ := h
  have hPos : 0 < 3 ^ exponent := Nat.pow_pos (by decide)
  have hCancel : factor = 3 * quotient := by
    have hEq : 3 ^ exponent * factor = 3 ^ exponent * (3 * quotient) := by
      rw [hQuot, Nat.pow_succ]
      simp [Nat.mul_assoc, Nat.mul_comm]
    exact Nat.eq_of_mul_eq_mul_left hPos hEq
  exact ⟨quotient, hCancel⟩

/-- **Spacing of odd rows.** Two odd inputs that carry the same tail to vines differ by a
multiple of `2 * 3^(tail length + 1)`. -/
theorem tail_rows_spacing
    {tail : LimbWord} {firstJoint secondJoint firstVine secondVine : Nat}
    (hFirst : WalksTo tail firstJoint firstVine)
    (hSecond : WalksTo tail secondJoint secondVine)
    (hFirstOdd : firstJoint % 2 = 1) (hSecondOdd : secondJoint % 2 = 1)
    (hFirstVine : firstVine % 3 = 0) (hSecondVine : secondVine % 3 = 0) :
    (2 * 3 ^ (tail.length + 1) : Int) ∣ (firstJoint : Int) - secondJoint := by
  have hCong := same_word_starts_congruent tail firstJoint secondJoint firstVine secondVine hFirst hSecond
  have h1 := walksTo_offset_equation_int hFirst
  have h2 := walksTo_offset_equation_int hSecond
  have hEq : (pathDivision tail : Int) * ((firstVine : Int) - secondVine) =
      (shootGrowth tail : Int) * ((firstJoint : Int) - secondJoint) := by
    rw [Int.mul_sub, Int.mul_sub]
    omega
  -- the vines differ by a multiple of three, and the difference of joints is even
  have hVineDiff : (3 : Int) ∣ (firstVine : Int) - secondVine := by omega
  obtain ⟨vinePart, hVinePart⟩ := hVineDiff
  obtain ⟨jointPart, hJointPart⟩ := hCong
  have hDivLen : (pathDivision tail : Int) = (3 : Int) ^ tail.length := by
    rw [pathDivision]
    push_cast
    rfl
  -- 3^(n+1) divides the difference of the joints
  have hThree : (3 : Int) ^ (tail.length + 1) ∣ (firstJoint : Int) - secondJoint := by
    have hProd : (3 : Int) ^ (tail.length + 1) * vinePart =
        (shootGrowth tail : Int) * ((3 : Int) ^ tail.length * jointPart) := by
      rw [hVinePart, hJointPart, hDivLen] at hEq
      rw [Int.pow_succ]
      calc (3 : Int) ^ tail.length * 3 * vinePart
          = (3 : Int) ^ tail.length * (3 * vinePart) := by rw [Int.mul_assoc]
        _ = (shootGrowth tail : Int) * ((3 : Int) ^ tail.length * jointPart) := hEq
    have hDvdProd : (3 : Int) ^ (tail.length + 1) ∣
        (shootGrowth tail : Int) * ((3 : Int) ^ tail.length * jointPart) := ⟨vinePart, hProd.symm⟩
    have hGrowth : (shootGrowth tail : Int) = (2 : Int) ^ totalDoublings tail := by
      rw [shootGrowth_eq_power]
      push_cast
      rfl
    rw [hGrowth] at hDvdProd
    have hNat : 3 ^ (tail.length + 1) ∣
        2 ^ totalDoublings tail * (3 ^ tail.length * jointPart.natAbs) := by
      have h := Int.natAbs_dvd_natAbs.mpr hDvdProd
      simpa [Int.natAbs_mul, Int.natAbs_pow] using h
    have hDropTwo : 3 ^ (tail.length + 1) ∣ 3 ^ tail.length * jointPart.natAbs :=
      (three_pow_coprime_two_pow (tail.length + 1) (totalDoublings tail)).dvd_of_dvd_mul_left hNat
    have hThreeFactor : 3 ∣ jointPart.natAbs := three_dvd_of_three_pow_succ_dvd_mul hDropTwo
    obtain ⟨third, hThird⟩ := hThreeFactor
    have hJointAbs : ((firstJoint : Int) - secondJoint).natAbs = 3 ^ tail.length * jointPart.natAbs := by
      rw [hJointPart, Int.natAbs_mul, Int.natAbs_pow]
      rfl
    have hNatDvd : 3 ^ (tail.length + 1) ∣ ((firstJoint : Int) - secondJoint).natAbs := by
      refine ⟨third, ?_⟩
      rw [hJointAbs, hThird, Nat.pow_succ]
      simp [Nat.mul_assoc]
    have hCast : ((3 ^ (tail.length + 1) : Nat) : Int) ∣
        ((((firstJoint : Int) - secondJoint).natAbs : Nat) : Int) := Int.ofNat_dvd.mpr hNatDvd
    exact Int.dvd_trans hCast (Int.natAbs_dvd.mpr (Int.dvd_refl _))
  have hTwo : (2 : Int) ∣ (firstJoint : Int) - secondJoint := by omega
  -- combine the coprime factors 2 and 3^(n+1)
  have hCop : Nat.Coprime 2 (3 ^ (tail.length + 1)) :=
    (three_pow_coprime_two_pow (tail.length + 1) 1).symm.coprime_dvd_right (by simp)
  have hNatTwo : 2 ∣ ((firstJoint : Int) - secondJoint).natAbs := by
    have h := Int.natAbs_dvd_natAbs.mpr hTwo
    simpa using h
  have hNatThree : 3 ^ (tail.length + 1) ∣ ((firstJoint : Int) - secondJoint).natAbs := by
    have h := Int.natAbs_dvd_natAbs.mpr hThree
    simpa [Int.natAbs_pow] using h
  have hProdNat : 2 * 3 ^ (tail.length + 1) ∣ ((firstJoint : Int) - secondJoint).natAbs :=
    hCop.mul_dvd_of_dvd_of_dvd hNatTwo hNatThree
  have hCast : ((2 * 3 ^ (tail.length + 1) : Nat) : Int) ∣
      ((((firstJoint : Int) - secondJoint).natAbs : Nat) : Int) := Int.ofNat_dvd.mpr hProdNat
  have hFinal := Int.dvd_trans hCast (Int.natAbs_dvd.mpr (Int.dvd_refl _))
  simpa using hFinal

/-- A walk along a word has only one finishing node. -/
theorem walksTo_deterministic :
    ∀ (word : LimbWord) (start firstFinish secondFinish : Nat),
      WalksTo word start firstFinish → WalksTo word start secondFinish →
      firstFinish = secondFinish := by
  intro word
  induction word with
  | nil =>
    intro start firstFinish secondFinish hFirst hSecond
    cases hFirst
    cases hSecond
    rfl
  | cons shoot rest ih =>
    intro start firstFinish secondFinish hFirst hSecond
    cases hFirst with
    | greenShoot hFirstStep hFirstRest =>
      cases hSecond with
      | greenShoot hSecondStep hSecondRest =>
        rename_i firstNext secondNext
        have hNext : firstNext = secondNext := by omega
        subst hNext
        exact ih _ _ _ hFirstRest hSecondRest
    | redShoot hFirstStep hFirstRest =>
      cases hSecond with
      | redShoot hSecondStep hSecondRest =>
        rename_i firstNext secondNext
        have hNext : firstNext = secondNext := by omega
        subst hNext
        exact ih _ _ _ hFirstRest hSecondRest

/-- If a positive multiple of `spacing` is strictly smaller than `spacing`, contradiction. -/
theorem not_pos_mul_lt_self {spacing factor : Nat} (hPos : factor ≥ 1)
    (hLt : spacing * factor < spacing) : False := by
  have : spacing * 1 ≤ spacing * factor := Nat.mul_le_mul_left spacing hPos
  omega

/-- **Only the first odd row can be small enough.** If an odd input carries the tail to a vine,
and it is smaller than the spacing `2 * 3^(tail length + 1)`, then it is the smallest such input. -/
theorem small_tail_row_is_first
    {tail : LimbWord} {joint vine otherJoint otherVine : Nat}
    (hWalk : WalksTo tail joint vine)
    (hOther : WalksTo tail otherJoint otherVine)
    (hOdd : joint % 2 = 1) (hOtherOdd : otherJoint % 2 = 1)
    (hVine : vine % 3 = 0) (hOtherVine : otherVine % 3 = 0)
    (hSmall : joint < 2 * 3 ^ (tail.length + 1)) :
    joint ≤ otherJoint := by
  have hSpacing := tail_rows_spacing hWalk hOther hOdd hOtherOdd hVine hOtherVine
  by_cases hLe : joint ≤ otherJoint
  · exact hLe
  · exfalso
    have hDiff : (joint : Int) - otherJoint = ((joint - otherJoint : Nat) : Int) := by omega
    rw [hDiff] at hSpacing
    have hNat : 2 * 3 ^ (tail.length + 1) ∣ joint - otherJoint := Int.ofNat_dvd.mp hSpacing
    obtain ⟨factor, hFactor⟩ := hNat
    have hFactorPos : factor ≥ 1 := by
      rcases Nat.eq_zero_or_pos factor with hZero | hPos
      · rw [hZero, Nat.mul_zero] at hFactor
        omega
      · exact hPos
    have hLt : 2 * 3 ^ (tail.length + 1) * factor < 2 * 3 ^ (tail.length + 1) := by omega
    exact not_pos_mul_lt_self hFactorPos hLt

/-- The published size bound, as an explicit hypothesis: the joint of a hypothetical self-graft
whose tail has the given length is smaller than the row spacing `2 * 3^(tail length + 1)`.
This is the content of the first-row argument that uses the published bounds on closed returns. -/
def JointBelowRowSpacing (tail : LimbWord) (joint : Nat) : Prop :=
  joint < 2 * 3 ^ (tail.length + 1)

/-- **First-row restriction.** Assume the joint of a hypothetical self-graft is below the row
spacing. If `firstJoint` is the smallest odd input that carries the tail to a vine `firstVine`,
and the vine reached from `firstJoint` does not pair back to `firstJoint`, then the tail admits
no self-graft, for either starting colour and any first green length. -/
theorem selfGraft_excluded_by_first_row
    {tail : LimbWord} {firstJoint firstVine greenCount startExp node joint vine : Nat}
    (hFirstWalk : WalksTo tail firstJoint firstVine)
    (hFirstOdd : firstJoint % 2 = 1) (hFirstVine : firstVine % 3 = 0)
    (hFirstSmallest : ∀ otherJoint otherVine, WalksTo tail otherJoint otherVine →
      otherJoint % 2 = 1 → otherVine % 3 = 0 → firstJoint ≤ otherJoint)
    (hWalk : WalksTo tail joint vine)
    (hJointOdd : joint % 2 = 1) (hVineMod : vine % 3 = 0)
    (hBound : JointBelowRowSpacing tail joint)
    (hGreenWalk : WalksTo (List.replicate greenCount SegmentStep.longStep) node joint)
    (hNode : node = 2 ^ startExp * vine + 1)
    (hJointRed : joint % 3 = 2)
    (hStart : startExp = 1 ∨ startExp = 2)
    (hVinePos : vine ≠ 0)
    (hMismatch : firstJoint ≠ requiredJoint firstVine) : False := by
  have hLe := small_tail_row_is_first hWalk hFirstWalk hJointOdd hFirstOdd hVineMod hFirstVine hBound
  have hGe := hFirstSmallest joint vine hWalk hJointOdd hVineMod
  have hEq : joint = firstJoint := by omega
  subst hEq
  have hPair := selfGraft_joint_eq_requiredJoint hGreenWalk hNode hJointRed hStart hVinePos
  -- the reached vine is the vine of the first row, because the walk is deterministic
  have hSameVine : vine = firstVine := walksTo_deterministic tail joint vine firstVine hWalk hFirstWalk
  rw [hSameVine] at hPair
  exact hMismatch hPair.1

/-- Two numbers below `modulus` whose difference is divisible by `modulus` are equal. -/
theorem eq_of_dvd_int_sub_of_lt {modulus left right : Nat}
    (hLeft : left < modulus) (hRight : right < modulus)
    (hDvd : (modulus : Int) ∣ (left : Int) - right) : left = right := by
  obtain ⟨factor, hFactor⟩ := hDvd
  have hMod : (modulus : Int) ≥ 0 := by omega
  rcases Int.lt_trichotomy factor 0 with hNeg | hZero | hPos
  · have hBound : (modulus : Int) * factor ≤ -(modulus : Int) := by
      have := Int.mul_le_mul_of_nonneg_left (show factor ≤ -1 by omega) hMod
      omega
    omega
  · rw [hZero, Int.mul_zero] at hFactor
    omega
  · have hBound : (modulus : Int) * factor ≥ (modulus : Int) := by
      have := Int.mul_le_mul_of_nonneg_left (show factor ≥ 1 by omega) hMod
      omega
    omega

/-- An odd start stays odd along the whole walk. -/
theorem walksTo_start_odd_finish_odd :
    ∀ (word : LimbWord) (start finish : Nat),
      WalksTo word start finish → start % 2 = 1 → finish % 2 = 1 := by
  intro word
  induction word with
  | nil =>
    intro start finish hWalk hOdd
    cases hWalk
    exact hOdd
  | cons shoot rest ih =>
    intro start finish hWalk hOdd
    cases hWalk with
    | greenShoot hStep hRest =>
      exact ih _ _ hRest (by omega)
    | redShoot hStep hRest =>
      exact ih _ _ hRest (by omega)

/-- **A beginning portion fixes the joint below its modulus.** Two inputs that follow the same
beginning portion and are both smaller than `3^(beginning length)` are equal. -/
theorem beginning_portion_fixes_joint
    {beginning : LimbWord} {joint other jointEnd otherEnd : Nat}
    (hWalk : WalksTo beginning joint jointEnd)
    (hOther : WalksTo beginning other otherEnd)
    (hSmall : joint < 3 ^ beginning.length)
    (hOtherSmall : other < 3 ^ beginning.length) :
    joint = other := by
  have hCong := same_word_starts_congruent beginning joint other jointEnd otherEnd hWalk hOther
  have hCast : ((3 ^ beginning.length : Nat) : Int) = (3 : Int) ^ beginning.length := by
    push_cast
    rfl
  rw [← hCast] at hCong
  exact eq_of_dvd_int_sub_of_lt hSmall hOtherSmall hCong

/-- **An end portion fixes the vine below its modulus.** Two vines reached through the same end
portion from odd nodes, both smaller than `2^(end doublings + 1)`, are equal. -/
theorem end_portion_fixes_vine
    {ending : LimbWord} {endStart otherEndStart vine otherVine : Nat}
    (hWalk : WalksTo ending endStart vine)
    (hOther : WalksTo ending otherEndStart otherVine)
    (hOdd : endStart % 2 = 1) (hOtherOdd : otherEndStart % 2 = 1)
    (hSmall : vine < 2 ^ (totalDoublings ending + 1))
    (hOtherSmall : otherVine < 2 ^ (totalDoublings ending + 1)) :
    vine = otherVine := by
  have hCong := same_word_odd_starts_finishes_congruent ending endStart otherEndStart vine otherVine
    hWalk hOther hOdd hOtherOdd
  have hCast : ((2 ^ (totalDoublings ending + 1) : Nat) : Int) =
      (2 : Int) ^ (totalDoublings ending + 1) := by
    push_cast
    rfl
  rw [← hCast] at hCong
  exact eq_of_dvd_int_sub_of_lt hSmall hOtherSmall hCong

/-- The published size bounds for the two ends, as an explicit hypothesis: the joint is smaller
than `3^(beginning length)` and the vine is smaller than `2^(end doublings + 1)`. -/
def EndsBelowPortionModuli (beginning ending : LimbWord) (joint vine : Nat) : Prop :=
  joint < 3 ^ beginning.length ∧ vine < 2 ^ (totalDoublings ending + 1)

/-- **Reading from the two ends.** The tail splits into a beginning portion, a middle, and an end
portion. `knownJoint` is an input below `3^(beginning length)` that follows the beginning portion,
and `knownVine` is a vine below `2^(end doublings + 1)` reached through the end portion from an odd
node. Assume the joint and vine of a hypothetical self-graft lie below those moduli, and the joint
is odd. Then the joint equals `knownJoint` and the vine equals `knownVine`, whatever the middle is.
If `knownVine` is not the vine required by `knownJoint`, there is no self-graft. -/
theorem selfGraft_excluded_by_end_portions
    {beginning middle ending : LimbWord}
    {greenCount startExp node joint vine knownJoint knownJointEnd knownEndStart knownVine : Nat}
    (hTail : WalksTo (beginning ++ middle ++ ending) joint vine)
    (hJointOdd : joint % 2 = 1)
    (hBounds : EndsBelowPortionModuli beginning ending joint vine)
    (hGreenWalk : WalksTo (List.replicate greenCount SegmentStep.longStep) node joint)
    (hNode : node = 2 ^ startExp * vine + 1)
    (hJointRed : joint % 3 = 2)
    (hStart : startExp = 1 ∨ startExp = 2)
    (hVineOdd : vine % 2 = 1) (hVineThree : vine % 3 = 0) (hVinePos : vine ≠ 0)
    (hKnownBegin : WalksTo beginning knownJoint knownJointEnd)
    (hKnownJointSmall : knownJoint < 3 ^ beginning.length)
    (hKnownEnd : WalksTo ending knownEndStart knownVine)
    (hKnownEndOdd : knownEndStart % 2 = 1)
    (hKnownVineSmall : knownVine < 2 ^ (totalDoublings ending + 1))
    (hMismatch : knownVine ≠ requiredVine knownJoint) : False := by
  rw [List.append_assoc] at hTail
  obtain ⟨afterBeginning, hBegin, hRest⟩ := walksTo_append beginning (middle ++ ending) joint vine hTail
  obtain ⟨endStart, hMiddle, hEnd⟩ := walksTo_append middle ending afterBeginning vine hRest
  have hJointEq : joint = knownJoint :=
    beginning_portion_fixes_joint hBegin hKnownBegin hBounds.1 hKnownJointSmall
  have hEndOdd : endStart % 2 = 1 :=
    walksTo_start_odd_finish_odd middle afterBeginning endStart
      hMiddle (walksTo_start_odd_finish_odd beginning joint afterBeginning hBegin hJointOdd)
  have hVineEq : vine = knownVine :=
    end_portion_fixes_vine hEnd hKnownEnd hEndOdd hKnownEndOdd hBounds.2 hKnownVineSmall
  have hPair := selfGraft_vine_eq_requiredVine hGreenWalk hNode hJointRed hStart
    hVineOdd hVineThree hVinePos
  rw [hJointEq, hVineEq] at hPair
  exact hMismatch hPair

/-- The tail `R2G1R2`. -/
def tailRedTwoGreenOneRedTwo : LimbWord :=
  [SegmentStep.shortStep, SegmentStep.shortStep, SegmentStep.longStep,
    SegmentStep.shortStep, SegmentStep.shortStep]

/-- The numerator of `R2G1R2`, generated from `-1`, is `187`. -/
theorem tailRedTwoGreenOneRedTwo_numerator : commonNumerator tailRedTwoGreenOneRedTwo = 187 := by
  decide

/-- `881` carries the tail `R2G1R2` to `231`. -/
theorem tailRedTwoGreenOneRedTwo_first_row : WalksTo tailRedTwoGreenOneRedTwo 881 231 := by
  refine WalksTo.redShoot (nextNode := 587) (by decide) ?_
  refine WalksTo.redShoot (nextNode := 391) (by decide) ?_
  refine WalksTo.greenShoot (nextNode := 521) (by decide) ?_
  refine WalksTo.redShoot (nextNode := 347) (by decide) ?_
  refine WalksTo.redShoot (nextNode := 231) (by decide) ?_
  exact WalksTo.stay 231

/-- The vine `231` requires the joint `617`. -/
theorem requiredJoint_231 : requiredJoint 231 = 617 := by
  decide

/-- The joint `881` requires the vine `165`. -/
theorem requiredVine_881 : requiredVine 881 = 165 := by
  decide

/-- **Example `R2G1R2`.** `881` is the smallest odd input that carries this tail to a vine:
every other such input differs from `881` by a multiple of the row spacing `2 * 3^6 = 1458`. -/
theorem tailRedTwoGreenOneRedTwo_first_row_smallest
    {joint vine : Nat}
    (hWalk : WalksTo tailRedTwoGreenOneRedTwo joint vine)
    (hOdd : joint % 2 = 1) (hVine : vine % 3 = 0) :
    881 ≤ joint := by
  have hSpacing := tail_rows_spacing tailRedTwoGreenOneRedTwo_first_row hWalk (by decide) hOdd
    (by decide) hVine
  have hLen : tailRedTwoGreenOneRedTwo.length = 5 := rfl
  rw [hLen] at hSpacing
  by_cases hLe : 881 ≤ joint
  · exact hLe
  · exfalso
    have hDiff : ((881 : Nat) : Int) - joint = ((881 - joint : Nat) : Int) := by omega
    rw [hDiff] at hSpacing
    have hNat : 2 * 3 ^ (5 + 1) ∣ 881 - joint := Int.ofNat_dvd.mp hSpacing
    obtain ⟨factor, hFactor⟩ := hNat
    have hFactorPos : factor ≥ 1 := by
      rcases Nat.eq_zero_or_pos factor with hZero | hPos
      · rw [hZero, Nat.mul_zero] at hFactor
        omega
      · exact hPos
    have hSpacingValue : 2 * 3 ^ (5 + 1) = 1458 := by decide
    rw [hSpacingValue] at hFactor
    have : 1458 * 1 ≤ 1458 * factor := Nat.mul_le_mul_left 1458 hFactorPos
    omega

/-- Under the published size bound, a self-graft through the tail `R2G1R2` is impossible. -/
theorem tailRedTwoGreenOneRedTwo_excluded
    {greenCount startExp node joint vine : Nat}
    (hWalk : WalksTo tailRedTwoGreenOneRedTwo joint vine)
    (hJointOdd : joint % 2 = 1) (hVineMod : vine % 3 = 0)
    (hBound : JointBelowRowSpacing tailRedTwoGreenOneRedTwo joint)
    (hGreenWalk : WalksTo (List.replicate greenCount SegmentStep.longStep) node joint)
    (hNode : node = 2 ^ startExp * vine + 1)
    (hJointRed : joint % 3 = 2)
    (hStart : startExp = 1 ∨ startExp = 2)
    (hVinePos : vine ≠ 0) : False := by
  apply selfGraft_excluded_by_first_row (firstJoint := 881) (firstVine := 231)
    tailRedTwoGreenOneRedTwo_first_row (by decide) (by decide) ?_ hWalk hJointOdd hVineMod hBound
    hGreenWalk hNode hJointRed hStart hVinePos ?_
  · intro otherJoint otherVine hOther hOtherOdd hOtherVine
    exact tailRedTwoGreenOneRedTwo_first_row_smallest hOther hOtherOdd hOtherVine
  · rw [requiredJoint_231]
    decide

end LeanStructural
