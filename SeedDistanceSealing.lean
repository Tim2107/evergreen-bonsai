import GreenStartModFiveSealed

/-!
# SeedDistanceSealing: seed distances, valuation sealing, and remainder families

Pure Nat. No outside hypotheses.

The unreduced denominator of the Balance Point is the change, from one shape-matched
scion candidate to the next, of the signed gap measured in rows of the unfiltered table.
A fixed finite valuation of that gap excludes gap zero. The mod-25 family and the mod-7
family are sealed by remainder arithmetic. A finite list of primes leaves slopes that
none of those primes divides.
-/

namespace LeanStructural

/-! ## Offset and numerator of a shoot path -/

/-- Offset accumulated by the shoots of a limb word.
The exact walk satisfies `3^length * bearer + shootOffset = 2^doublings * startingSeed`. -/
def shootOffset : LimbWord → Nat
  | [] => 0
  | _shoot :: rest => 2 ^ totalDoublings rest + 3 * shootOffset rest

/-- Growth of the shoot path alone, before planting. -/
def shootGrowth (word : LimbWord) : Nat := 2 ^ totalDoublings word

/-- Division of the shoot path: three to the number of shoots. -/
def pathDivision (word : LimbWord) : Nat := 3 ^ word.length

/-- Growth after planting the bearer: four times the shoot growth. -/
def plantedGrowth (word : LimbWord) : Nat := 4 * shootGrowth word

theorem shootOffset_nil : shootOffset [] = 0 := rfl

theorem shootOffset_cons (shoot : SegmentStep) (rest : LimbWord) :
    shootOffset (shoot :: rest) = 2 ^ totalDoublings rest + 3 * shootOffset rest := rfl

theorem pathDivision_cons (shoot : SegmentStep) (rest : LimbWord) :
    pathDivision (shoot :: rest) = 3 * pathDivision rest := by
  simp [pathDivision, Nat.pow_succ, Nat.mul_comm]

theorem shootGrowth_cons (shoot : SegmentStep) (rest : LimbWord) :
    shootGrowth (shoot :: rest) = 2 ^ doublingCost shoot * shootGrowth rest := by
  simp [shootGrowth, totalDoublings, Nat.pow_add]

/-- Exact walk equation before planting. -/
theorem walksTo_offset_equation {word : LimbWord} {startingSeed bearer : Nat}
    (hWalk : WalksTo word startingSeed bearer) :
    pathDivision word * bearer + shootOffset word = shootGrowth word * startingSeed := by
  induction hWalk with
  | stay node =>
    simp [pathDivision, shootOffset, shootGrowth, totalDoublings]
  | @greenShoot rest node nextNode bearer hGreen _ ih =>
    rw [pathDivision_cons, shootOffset_cons, shootGrowth_cons]
    have hCost : doublingCost SegmentStep.longStep = 2 := rfl
    rw [hCost]
    have hPow : 2 ^ 2 = 4 := rfl
    rw [hPow]
    calc
      3 * pathDivision rest * bearer + (2 ^ totalDoublings rest + 3 * shootOffset rest)
          = 3 * (pathDivision rest * bearer + shootOffset rest) + 2 ^ totalDoublings rest := by
            simp [Nat.mul_add, Nat.mul_assoc, Nat.add_comm, Nat.add_left_comm]
      _ = 3 * (shootGrowth rest * nextNode) + 2 ^ totalDoublings rest := by
            rw [ih]
      _ = shootGrowth rest * (3 * nextNode) + shootGrowth rest := by
            have hG : shootGrowth rest = 2 ^ totalDoublings rest := rfl
            rw [← hG]
            simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ = shootGrowth rest * (3 * nextNode + 1) := by
            simp [Nat.mul_add]
      _ = shootGrowth rest * (4 * node) := by
            rw [hGreen]
      _ = 4 * shootGrowth rest * node := by
            simp [Nat.mul_comm, Nat.mul_left_comm]
  | @redShoot rest node nextNode bearer hRed _ ih =>
    rw [pathDivision_cons, shootOffset_cons, shootGrowth_cons]
    have hCost : doublingCost SegmentStep.shortStep = 1 := rfl
    rw [hCost]
    have hPow : 2 ^ 1 = 2 := rfl
    rw [hPow]
    calc
      3 * pathDivision rest * bearer + (2 ^ totalDoublings rest + 3 * shootOffset rest)
          = 3 * (pathDivision rest * bearer + shootOffset rest) + 2 ^ totalDoublings rest := by
            simp [Nat.mul_add, Nat.mul_assoc, Nat.add_comm, Nat.add_left_comm]
      _ = 3 * (shootGrowth rest * nextNode) + 2 ^ totalDoublings rest := by
            rw [ih]
      _ = shootGrowth rest * (3 * nextNode) + shootGrowth rest := by
            have hG : shootGrowth rest = 2 ^ totalDoublings rest := rfl
            rw [← hG]
            simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ = shootGrowth rest * (3 * nextNode + 1) := by
            simp [Nat.mul_add]
      _ = shootGrowth rest * (2 * node) := by
            rw [hRed]
      _ = 2 * shootGrowth rest * node := by
            simp [Nat.mul_comm, Nat.mul_left_comm]

/-- A nonempty shoot path has offset large enough for the planted numerator to be natural. -/
theorem pathDivision_le_four_shootOffset {word : LimbWord} (hNonempty : word ≠ []) :
    pathDivision word ≤ 4 * shootOffset word := by
  induction word with
  | nil => exact absurd rfl hNonempty
  | cons shoot rest ih =>
    cases rest with
    | nil =>
      cases shoot <;> decide
    | cons next tail =>
      have hRest : next :: tail ≠ [] := by simp
      have ihRest := ih hRest
      rw [pathDivision_cons, shootOffset_cons]
      -- 3 * division_rest <= 3 * 4 * offset_rest <= 4 * (growth_rest + 3 * offset_rest)
      have hMul : 3 * pathDivision (next :: tail) ≤ 3 * (4 * shootOffset (next :: tail)) :=
        Nat.mul_le_mul_left 3 ihRest
      have hBound : 3 * (4 * shootOffset (next :: tail)) ≤
          4 * (2 ^ totalDoublings (next :: tail) + 3 * shootOffset (next :: tail)) := by
        simp [Nat.mul_add]
        omega
      exact Nat.le_trans hMul hBound

/-- Balance Point numerator after planting, for a nonempty path. -/
def balanceNumerator (word : LimbWord) : Nat :=
  4 * shootOffset word - pathDivision word

/-- Planting identity: division * plantedSeed + balanceNumerator = plantedGrowth * startingSeed. -/
theorem walksTo_planting_equation {word : LimbWord} {startingSeed bearer : Nat}
    (hNonempty : word ≠ [])
    (hWalk : WalksTo word startingSeed bearer) :
    pathDivision word * planting bearer + balanceNumerator word =
      plantedGrowth word * startingSeed := by
  have hOffset := walksTo_offset_equation hWalk
  have hLe := pathDivision_le_four_shootOffset hNonempty
  unfold planting balanceNumerator plantedGrowth
  have hExpand :
      pathDivision word * (4 * bearer + 1) + (4 * shootOffset word - pathDivision word) =
        4 * (pathDivision word * bearer + shootOffset word) := by
    have hDist : pathDivision word * (4 * bearer + 1) =
        4 * (pathDivision word * bearer) + pathDivision word := by
      simp [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    rw [hDist]
    omega
  rw [hExpand, hOffset]
  simp [Nat.mul_assoc, Nat.mul_comm]

/-! ## The denominator is the change in the row gap -/

/-- Unreduced Balance Point denominator when the column is outgrowing. -/
def outgrowingSlope (word : LimbWord) : Nat :=
  plantedGrowth word - pathDivision word

/-- Unreduced Balance Point denominator when the column is shrinking. -/
def shrinkingSlope (word : LimbWord) : Nat :=
  pathDivision word - plantedGrowth word

/-- Outgrowing columns: from one shape-matched scion candidate to the next,
the planted row advances by the planted growth and the original row advances by the division.
If the current row gap is `gap`, the next row gap is `gap + outgrowingSlope`. -/
theorem outgrowing_rowGap_step {word : LimbWord}
    {originalRow plantedRow gap nextOriginal nextPlanted : Nat}
    (hOut : pathDivision word ≤ plantedGrowth word)
    (hGap : plantedRow = originalRow + gap)
    (hOriginal : nextOriginal = originalRow + pathDivision word)
    (hPlanted : nextPlanted = plantedRow + plantedGrowth word) :
    nextPlanted = nextOriginal + (gap + outgrowingSlope word) := by
  unfold outgrowingSlope
  omega

/-- Shrinking columns: the row gap, measured from the planted row to the original row,
increases by the shrinking slope. -/
theorem shrinking_rowGap_step {word : LimbWord}
    {originalRow plantedRow gap nextOriginal nextPlanted : Nat}
    (hShrink : plantedGrowth word ≤ pathDivision word)
    (hGap : originalRow = plantedRow + gap)
    (hOriginal : nextOriginal = originalRow + pathDivision word)
    (hPlanted : nextPlanted = plantedRow + plantedGrowth word) :
    nextOriginal = nextPlanted + (gap + shrinkingSlope word) := by
  unfold shrinkingSlope
  omega

/-- The examples `G2R2`, `G1R2G1` and `G1R1G1R1` share the unreduced denominator 175. -/
theorem denominator_examples_175 :
    outgrowingSlope [SegmentStep.longStep, SegmentStep.longStep, SegmentStep.shortStep, SegmentStep.shortStep] = 175 ∧
    outgrowingSlope [SegmentStep.longStep, SegmentStep.shortStep, SegmentStep.shortStep, SegmentStep.longStep] = 175 ∧
    outgrowingSlope [SegmentStep.longStep, SegmentStep.shortStep, SegmentStep.longStep, SegmentStep.shortStep] = 175 := by
  decide

/-- The same examples have Balance Point numerators 211, 331 and 259. -/
theorem balanceNumerator_examples :
    balanceNumerator [SegmentStep.longStep, SegmentStep.longStep, SegmentStep.shortStep, SegmentStep.shortStep] = 211 ∧
    balanceNumerator [SegmentStep.longStep, SegmentStep.shortStep, SegmentStep.shortStep, SegmentStep.longStep] = 331 ∧
    balanceNumerator [SegmentStep.longStep, SegmentStep.shortStep, SegmentStep.longStep, SegmentStep.shortStep] = 259 := by
  decide

/-! ## Valuation rule -/

/-- If `prime^depth` divides `start` but `prime^(depth+1)` does not, and `prime^(depth+1)` divides
the spacing, then every later member `start + step * spacing` keeps exactly that divisibility. -/
theorem valuation_fixed_along_progression
    {prime depth start spacing step : Nat}
    (hDiv : prime ^ depth ∣ start)
    (hNot : ¬ prime ^ (depth + 1) ∣ start)
    (hSpacing : prime ^ (depth + 1) ∣ spacing) :
    prime ^ depth ∣ start + step * spacing ∧
      ¬ prime ^ (depth + 1) ∣ start + step * spacing := by
  constructor
  · have hStep : prime ^ depth ∣ step * spacing := by
      have : prime ^ depth ∣ spacing :=
        Nat.dvd_trans (Nat.pow_dvd_pow prime (Nat.le_succ depth)) hSpacing
      exact Nat.dvd_trans this (Nat.dvd_mul_left spacing step)
    exact Nat.dvd_add hDiv hStep
  · intro hLater
    have hStep : prime ^ (depth + 1) ∣ step * spacing :=
      Nat.dvd_trans hSpacing (Nat.dvd_mul_left spacing step)
    have hStart : prime ^ (depth + 1) ∣ start := by
      have hDiff : prime ^ (depth + 1) ∣ (start + step * spacing) - step * spacing :=
        Nat.dvd_sub hLater hStep
      simpa using hDiff
    exact hNot hStart

/-- A nonzero gap with a fixed finite prime depth cannot be zero, because zero is divisible
by every power of the prime. -/
theorem fixed_valuation_excludes_zero
    {prime depth gap : Nat}
    (_hPrime : prime ≥ 2)
    (_hDiv : prime ^ depth ∣ gap)
    (hNot : ¬ prime ^ (depth + 1) ∣ gap) :
    gap ≠ 0 := by
  intro hZero
  apply hNot
  rw [hZero]
  exact Nat.dvd_zero _

/-! ## Modulo 25 family -/

/-- Two green shoots reflect the remainder about 2, modulo 25. -/
theorem greenPair_modTwentyFive {node middle endNode : Nat}
    (hFirst : 3 * middle + 1 = 4 * node)
    (hSecond : 3 * endNode + 1 = 4 * middle) :
    (endNode + node) % 25 = 2 % 25 := by
  omega

/-- Four green shoots preserve the remainder modulo 25. -/
theorem greenFour_preserves_modTwentyFive
    {node a b c endNode : Nat}
    (h1 : 3 * a + 1 = 4 * node)
    (h2 : 3 * b + 1 = 4 * a)
    (h3 : 3 * c + 1 = 4 * b)
    (h4 : 3 * endNode + 1 = 4 * c) :
    endNode % 25 = node % 25 := by
  omega

/-- A green run whose length leaves remainder 2 modulo 4 reflects the remainder about 2, modulo 25. -/
theorem greenRun_twoModFour_modTwentyFive :
    ∀ (greenCount node bearer : Nat), greenCount % 4 = 2 →
      WalksTo (List.replicate greenCount SegmentStep.longStep) node bearer →
      (bearer + node) % 25 = 2 % 25 := by
  intro greenCount
  induction greenCount using Nat.strongRecOn with
  | ind greenCount ih =>
    intro node bearer hMod hWalk
    by_cases hSmall : greenCount < 4
    · have hTwo : greenCount = 2 := by omega
      subst hTwo
      cases hWalk with
      | greenShoot h1 hRest =>
        cases hRest with
        | greenShoot h2 hTail =>
          cases hTail
          exact greenPair_modTwentyFive h1 h2
    · have hGe : greenCount ≥ 4 := by omega
      obtain ⟨smaller, hEq⟩ : ∃ smaller, greenCount = smaller + 4 := ⟨greenCount - 4, by omega⟩
      subst hEq
      cases hWalk with
      | greenShoot h1 hRest =>
        cases hRest with
        | greenShoot h2 hRest2 =>
          cases hRest2 with
          | greenShoot h3 hRest3 =>
            cases hRest3 with
            | greenShoot h4 hTail =>
              have hFour := greenFour_preserves_modTwentyFive h1 h2 h3 h4
              have hTailMod := ih smaller (by omega) _ bearer (by omega) hTail
              omega


/-- One red shoot at the front of a red run. -/
theorem redRun_succ_step {count node bearer : Nat}
    (hWalk : WalksTo (List.replicate (count + 1) SegmentStep.shortStep) node bearer) :
    ∃ nextNode,
      3 * nextNode + 1 = 2 * node ∧
        WalksTo (List.replicate count SegmentStep.shortStep) nextNode bearer := by
  rw [List.replicate_succ] at hWalk
  cases hWalk with
  | redShoot hRed hRest => exact ⟨_, hRed, hRest⟩

/-- An empty walk stays at its node. -/
theorem walk_nil_eq {node bearer : Nat} (hWalk : WalksTo [] node bearer) : bearer = node := by
  cases hWalk
  rfl

/-- Ten red shoots preserve the remainder modulo 25. -/
theorem redShoot_modTwentyFive {node nextNode : Nat}
    (hRed : 3 * nextNode + 1 = 2 * node) :
    nextNode % 25 = (9 * node + 8) % 25 := by
  omega



theorem affine_mod_congr {modulus slope intercept current node : Nat}
    (h : current % modulus = node % modulus) :
    (slope * current + intercept) % modulus = (slope * node + intercept) % modulus := by
  have hL : (slope * current + intercept) % modulus =
      (slope % modulus * (current % modulus) % modulus + intercept % modulus) % modulus := by
    rw [Nat.add_mod, Nat.mul_mod]
  have hR : (slope * node + intercept) % modulus =
      (slope % modulus * (node % modulus) % modulus + intercept % modulus) % modulus := by
    rw [Nat.add_mod, Nat.mul_mod]
  rw [hL, hR, h]

theorem add_mod_congr_left {modulus left left' right : Nat}
    (h : left % modulus = left' % modulus) :
    (left + right) % modulus = (left' + right) % modulus := by
  have hL : (left + right) % modulus = (left % modulus + right % modulus) % modulus := Nat.add_mod _ _ _
  have hR : (left' + right) % modulus = (left' % modulus + right % modulus) % modulus := Nat.add_mod _ _ _
  rw [hL, hR, h]

/-- Compose one red step modulo 25 with an affine description of the current node. -/
theorem redStep_compose_modTwentyFive
    {node current nextNode slope intercept nextSlope nextIntercept : Nat}
    (hCurrent : current % 25 = (slope * node + intercept) % 25)
    (hStep : nextNode % 25 = (9 * current + 8) % 25)
    (hSlope : nextSlope % 25 = (9 * slope) % 25)
    (hIntercept : nextIntercept % 25 = (9 * intercept + 8) % 25) :
    nextNode % 25 = (nextSlope * node + nextIntercept) % 25 := by
  have hSub := affine_mod_congr (modulus := 25) (slope := 9) (intercept := 8) hCurrent
  have hExpand : (9 * (slope * node + intercept) + 8) % 25 =
      ((9 * slope) * node + (9 * intercept + 8)) % 25 := by
    congr 1
    simp [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
  have hSlope' : (9 * slope) % 25 = nextSlope % 25 := hSlope.symm
  have hCoeff := affine_mod_congr (modulus := 25) (slope := node) (intercept := 9 * intercept + 8)
      (current := 9 * slope) (node := nextSlope) hSlope'
  have hCoeff' : ((9 * slope) * node + (9 * intercept + 8)) % 25 =
      (nextSlope * node + (9 * intercept + 8)) % 25 := by
    simpa [Nat.mul_comm] using hCoeff
  have hInt : (9 * intercept + 8) % 25 = nextIntercept % 25 := hIntercept.symm
  have hAdd : (nextSlope * node + (9 * intercept + 8)) % 25 =
      (nextSlope * node + nextIntercept) % 25 := by
    rw [Nat.add_comm (nextSlope * node), Nat.add_comm (nextSlope * node)]
    exact add_mod_congr_left hInt
  rw [hStep, hSub, hExpand, hCoeff', hAdd]

theorem redTen_preserves_modTwentyFive {node bearer : Nat}
    (hWalk : WalksTo (List.replicate 10 SegmentStep.shortStep) node bearer) :
    bearer % 25 = node % 25 := by
  obtain ⟨n1, h1, hWalk⟩ := redRun_succ_step (count := 9) hWalk
  obtain ⟨n2, h2, hWalk⟩ := redRun_succ_step (count := 8) hWalk
  obtain ⟨n3, h3, hWalk⟩ := redRun_succ_step (count := 7) hWalk
  obtain ⟨n4, h4, hWalk⟩ := redRun_succ_step (count := 6) hWalk
  obtain ⟨n5, h5, hWalk⟩ := redRun_succ_step (count := 5) hWalk
  obtain ⟨n6, h6, hWalk⟩ := redRun_succ_step (count := 4) hWalk
  obtain ⟨n7, h7, hWalk⟩ := redRun_succ_step (count := 3) hWalk
  obtain ⟨n8, h8, hWalk⟩ := redRun_succ_step (count := 2) hWalk
  obtain ⟨n9, h9, hWalk⟩ := redRun_succ_step (count := 1) hWalk
  obtain ⟨n10, h10, hWalk⟩ := redRun_succ_step (count := 0) hWalk
  have hEnd := walk_nil_eq hWalk
  have m1 := redShoot_modTwentyFive h1
  have m2 := redShoot_modTwentyFive h2
  have m3 := redShoot_modTwentyFive h3
  have m4 := redShoot_modTwentyFive h4
  have m5 := redShoot_modTwentyFive h5
  have m6 := redShoot_modTwentyFive h6
  have m7 := redShoot_modTwentyFive h7
  have m8 := redShoot_modTwentyFive h8
  have m9 := redShoot_modTwentyFive h9
  have m10 := redShoot_modTwentyFive h10
  have c1 : n1 % 25 = (9 * node + 8) % 25 := m1
  have c2 : n2 % 25 = (6 * node + 5) % 25 :=
    redStep_compose_modTwentyFive c1 m2 (by decide) (by decide)
  have c3 : n3 % 25 = (4 * node + 3) % 25 :=
    redStep_compose_modTwentyFive c2 m3 (by decide) (by decide)
  have c4 : n4 % 25 = (11 * node + 10) % 25 :=
    redStep_compose_modTwentyFive c3 m4 (by decide) (by decide)
  have c5 : n5 % 25 = (24 * node + 23) % 25 :=
    redStep_compose_modTwentyFive c4 m5 (by decide) (by decide)
  have c6 : n6 % 25 = (16 * node + 15) % 25 :=
    redStep_compose_modTwentyFive c5 m6 (by decide) (by decide)
  have c7 : n7 % 25 = (19 * node + 18) % 25 :=
    redStep_compose_modTwentyFive c6 m7 (by decide) (by decide)
  have c8 : n8 % 25 = (21 * node + 20) % 25 :=
    redStep_compose_modTwentyFive c7 m8 (by decide) (by decide)
  have c9 : n9 % 25 = (14 * node + 13) % 25 :=
    redStep_compose_modTwentyFive c8 m9 (by decide) (by decide)
  have c10 : n10 % 25 = (1 * node + 0) % 25 :=
    redStep_compose_modTwentyFive c9 m10 (by decide) (by decide)
  rw [hEnd, c10]
  simp

/-- Seven red shoots send the remainder to `19 * node + 18` modulo 25. -/
theorem redSeven_modTwentyFive {node bearer : Nat}
    (hWalk : WalksTo (List.replicate 7 SegmentStep.shortStep) node bearer) :
    bearer % 25 = (19 * node + 18) % 25 := by
  obtain ⟨n1, h1, hWalk⟩ := redRun_succ_step (count := 6) hWalk
  obtain ⟨n2, h2, hWalk⟩ := redRun_succ_step (count := 5) hWalk
  obtain ⟨n3, h3, hWalk⟩ := redRun_succ_step (count := 4) hWalk
  obtain ⟨n4, h4, hWalk⟩ := redRun_succ_step (count := 3) hWalk
  obtain ⟨n5, h5, hWalk⟩ := redRun_succ_step (count := 2) hWalk
  obtain ⟨n6, h6, hWalk⟩ := redRun_succ_step (count := 1) hWalk
  obtain ⟨n7, h7, hWalk⟩ := redRun_succ_step (count := 0) hWalk
  have hEnd := walk_nil_eq hWalk
  have m1 := redShoot_modTwentyFive h1
  have m2 := redShoot_modTwentyFive h2
  have m3 := redShoot_modTwentyFive h3
  have m4 := redShoot_modTwentyFive h4
  have m5 := redShoot_modTwentyFive h5
  have m6 := redShoot_modTwentyFive h6
  have m7 := redShoot_modTwentyFive h7
  have c1 : n1 % 25 = (9 * node + 8) % 25 := m1
  have c2 : n2 % 25 = (6 * node + 5) % 25 :=
    redStep_compose_modTwentyFive c1 m2 (by decide) (by decide)
  have c3 : n3 % 25 = (4 * node + 3) % 25 :=
    redStep_compose_modTwentyFive c2 m3 (by decide) (by decide)
  have c4 : n4 % 25 = (11 * node + 10) % 25 :=
    redStep_compose_modTwentyFive c3 m4 (by decide) (by decide)
  have c5 : n5 % 25 = (24 * node + 23) % 25 :=
    redStep_compose_modTwentyFive c4 m5 (by decide) (by decide)
  have c6 : n6 % 25 = (16 * node + 15) % 25 :=
    redStep_compose_modTwentyFive c5 m6 (by decide) (by decide)
  have c7 : n7 % 25 = (19 * node + 18) % 25 :=
    redStep_compose_modTwentyFive c6 m7 (by decide) (by decide)
  rw [hEnd, c7]

/-- A red run whose length leaves remainder 7 modulo 10 acts as seven red shoots, modulo 25. -/
theorem redRun_sevenModTen_modTwentyFive :
    ∀ (redCount node bearer : Nat), redCount % 10 = 7 →
      WalksTo (List.replicate redCount SegmentStep.shortStep) node bearer →
      bearer % 25 = (19 * node + 18) % 25 := by
  intro redCount
  induction redCount using Nat.strongRecOn with
  | ind redCount ih =>
    intro node bearer hMod hWalk
    by_cases hSmall : redCount < 10
    · have hSeven : redCount = 7 := by omega
      subst hSeven
      exact redSeven_modTwentyFive hWalk
    · obtain ⟨smaller, hEq⟩ : ∃ smaller, redCount = smaller + 10 := ⟨redCount - 10, by omega⟩
      subst hEq
      -- split off ten red shoots
      have hSplit : List.replicate (smaller + 10) SegmentStep.shortStep =
          List.replicate 10 SegmentStep.shortStep ++ List.replicate smaller SegmentStep.shortStep := by
        rw [Nat.add_comm]
        exact (List.replicate_append_replicate (n := 10) (m := smaller) (a := SegmentStep.shortStep)).symm
      rw [hSplit] at hWalk
      obtain ⟨middle, hTen, hTail⟩ := WalksTo.split_append hWalk
      have hPres := redTen_preserves_modTwentyFive hTen
      have hTailMod := ih smaller (by omega) middle bearer (by omega) hTail
      omega

/-- The three-segment green-start word `G_a R_b G_c`. -/
def threeSegmentGreenRedGreen (firstGreen redLength secondGreen : Nat) : LimbWord :=
  List.replicate firstGreen SegmentStep.longStep ++
    List.replicate redLength SegmentStep.shortStep ++
    List.replicate secondGreen SegmentStep.longStep

/-- If both green lengths leave remainder 2 modulo 4 and the red length leaves remainder 7 modulo 10,
the planted seed is the starting seed plus 10, modulo 25. -/
theorem threeSegment_modTwentyFive_planted
    {firstGreen redLength secondGreen startingSeed bearer : Nat}
    (hFirst : firstGreen % 4 = 2)
    (hRed : redLength % 10 = 7)
    (hSecond : secondGreen % 4 = 2)
    (hWalk : WalksTo (threeSegmentGreenRedGreen firstGreen redLength secondGreen) startingSeed bearer) :
    planting bearer % 25 = (startingSeed + 10) % 25 := by
  unfold threeSegmentGreenRedGreen at hWalk
  rw [List.append_assoc] at hWalk
  obtain ⟨afterFirst, hGreen1, hRest⟩ := WalksTo.split_append hWalk
  obtain ⟨afterRed, hRedWalk, hGreen2⟩ := WalksTo.split_append hRest
  have hG1 := greenRun_twoModFour_modTwentyFive firstGreen startingSeed afterFirst hFirst hGreen1
  have hR := redRun_sevenModTen_modTwentyFive redLength afterFirst afterRed hRed hRedWalk
  have hG2 := greenRun_twoModFour_modTwentyFive secondGreen afterRed bearer hSecond hGreen2
  unfold planting
  omega

/-- The mod-25 family is sealed at the vine-tip. -/
theorem threeSegment_modTwentyFive_family_sealed
    (firstGreen redLength secondGreen : Nat)
    (hFirst : firstGreen % 4 = 2)
    (hRed : redLength % 10 = 7)
    (hSecond : secondGreen % 4 = 2) :
    ∀ startingSeed bearer,
      WalksTo (threeSegmentGreenRedGreen firstGreen redLength secondGreen) startingSeed bearer →
      planting bearer ≠ startingSeed := by
  intro startingSeed bearer hWalk hPlant
  have hMod := threeSegment_modTwentyFive_planted hFirst hRed hSecond hWalk
  rw [hPlant] at hMod
  omega

/-- `G2R7G6` belongs to the mod-25 family. -/
theorem greenTwo_redSeven_greenSix_sealed :
    ∀ startingSeed bearer,
      WalksTo (threeSegmentGreenRedGreen 2 7 6) startingSeed bearer →
      planting bearer ≠ startingSeed :=
  threeSegment_modTwentyFive_family_sealed 2 7 6 (by decide) (by decide) (by decide)

/-! ## Modulo 7 family -/

/-- Two green shoots preserve the remainder modulo 7. -/
theorem greenPair_preserves_modSeven {node middle endNode : Nat}
    (hFirst : 3 * middle + 1 = 4 * node)
    (hSecond : 3 * endNode + 1 = 4 * middle) :
    endNode % 7 = node % 7 := by
  omega

/-- An even green run preserves the remainder modulo 7. -/
theorem evenGreenRun_preserves_modSeven :
    ∀ (greenCount node bearer : Nat), greenCount % 2 = 0 →
      WalksTo (List.replicate greenCount SegmentStep.longStep) node bearer →
      bearer % 7 = node % 7 := by
  intro greenCount
  induction greenCount using Nat.strongRecOn with
  | ind greenCount ih =>
    intro node bearer hEven hWalk
    by_cases hZero : greenCount = 0
    · subst hZero
      cases hWalk
      rfl
    · obtain ⟨smaller, hEq⟩ : ∃ smaller, greenCount = smaller + 2 := ⟨greenCount - 2, by omega⟩
      subst hEq
      cases hWalk with
      | greenShoot h1 hRest =>
        cases hRest with
        | greenShoot h2 hTail =>
          have hPair := greenPair_preserves_modSeven h1 h2
          have hTailMod := ih smaller (by omega) _ bearer (by omega) hTail
          omega

/-- Compose one affine residue step with an affine description of the current node. -/
theorem affineStep_compose
    {modulus multiplier shift node current nextNode slope intercept nextSlope nextIntercept : Nat}
    (hCurrent : current % modulus = (slope * node + intercept) % modulus)
    (hStep : nextNode % modulus = (multiplier * current + shift) % modulus)
    (hSlope : nextSlope % modulus = (multiplier * slope) % modulus)
    (hIntercept : nextIntercept % modulus = (multiplier * intercept + shift) % modulus) :
    nextNode % modulus = (nextSlope * node + nextIntercept) % modulus := by
  have hSub := affine_mod_congr (modulus := modulus) (slope := multiplier) (intercept := shift) hCurrent
  have hExpand : (multiplier * (slope * node + intercept) + shift) % modulus =
      ((multiplier * slope) * node + (multiplier * intercept + shift)) % modulus := by
    congr 1
    simp [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
  have hSlope' : (multiplier * slope) % modulus = nextSlope % modulus := hSlope.symm
  have hCoeff := affine_mod_congr (modulus := modulus) (slope := node)
      (intercept := multiplier * intercept + shift)
      (current := multiplier * slope) (node := nextSlope) hSlope'
  have hCoeff' : ((multiplier * slope) * node + (multiplier * intercept + shift)) % modulus =
      (nextSlope * node + (multiplier * intercept + shift)) % modulus := by
    simpa [Nat.mul_comm] using hCoeff
  have hInt : (multiplier * intercept + shift) % modulus = nextIntercept % modulus := hIntercept.symm
  have hAdd : (nextSlope * node + (multiplier * intercept + shift)) % modulus =
      (nextSlope * node + nextIntercept) % modulus := by
    rw [Nat.add_comm (nextSlope * node), Nat.add_comm (nextSlope * node)]
    exact add_mod_congr_left hInt
  rw [hStep, hSub, hExpand, hCoeff', hAdd]

theorem redShoot_modSeven {node nextNode : Nat}
    (hRed : 3 * nextNode + 1 = 2 * node) :
    nextNode % 7 = (3 * node + 2) % 7 := by
  omega

theorem redSix_preserves_modSeven {node bearer : Nat}
    (hWalk : WalksTo (List.replicate 6 SegmentStep.shortStep) node bearer) :
    bearer % 7 = node % 7 := by
  obtain ⟨n1, h1, hWalk⟩ := redRun_succ_step (count := 5) hWalk
  obtain ⟨n2, h2, hWalk⟩ := redRun_succ_step (count := 4) hWalk
  obtain ⟨n3, h3, hWalk⟩ := redRun_succ_step (count := 3) hWalk
  obtain ⟨n4, h4, hWalk⟩ := redRun_succ_step (count := 2) hWalk
  obtain ⟨n5, h5, hWalk⟩ := redRun_succ_step (count := 1) hWalk
  obtain ⟨n6, h6, hWalk⟩ := redRun_succ_step (count := 0) hWalk
  have hEnd := walk_nil_eq hWalk
  have m1 := redShoot_modSeven h1
  have m2 := redShoot_modSeven h2
  have m3 := redShoot_modSeven h3
  have m4 := redShoot_modSeven h4
  have m5 := redShoot_modSeven h5
  have m6 := redShoot_modSeven h6
  have c1 : n1 % 7 = (3 * node + 2) % 7 := m1
  have c2 : n2 % 7 = (2 * node + 1) % 7 :=
    affineStep_compose (modulus := 7) (multiplier := 3) (shift := 2) c1 m2 (by decide) (by decide)
  have c3 : n3 % 7 = (6 * node + 5) % 7 :=
    affineStep_compose (modulus := 7) (multiplier := 3) (shift := 2) c2 m3 (by decide) (by decide)
  have c4 : n4 % 7 = (4 * node + 3) % 7 :=
    affineStep_compose (modulus := 7) (multiplier := 3) (shift := 2) c3 m4 (by decide) (by decide)
  have c5 : n5 % 7 = (5 * node + 4) % 7 :=
    affineStep_compose (modulus := 7) (multiplier := 3) (shift := 2) c4 m5 (by decide) (by decide)
  have c6 : n6 % 7 = (1 * node + 0) % 7 :=
    affineStep_compose (modulus := 7) (multiplier := 3) (shift := 2) c5 m6 (by decide) (by decide)
  rw [hEnd, c6]
  simp

/-- Two red shoots send the remainder to `4 * node + 1`? Checked below by the planted difference. -/
theorem redTwo_modSeven {node middle bearer : Nat}
    (hFirst : 3 * middle + 1 = 2 * node)
    (hSecond : 3 * bearer + 1 = 2 * middle) :
    planting bearer % 7 = (node + 5) % 7 := by
  unfold planting
  omega

/-- A red run whose length leaves remainder 2 modulo 6 acts as two red shoots, modulo 7. -/
theorem redRun_twoModSix_modSeven :
    ∀ (redCount node bearer : Nat), redCount % 6 = 2 →
      WalksTo (List.replicate redCount SegmentStep.shortStep) node bearer →
      planting bearer % 7 = (node + 5) % 7 := by
  intro redCount
  induction redCount using Nat.strongRecOn with
  | ind redCount ih =>
    intro node bearer hMod hWalk
    by_cases hSmall : redCount < 6
    · have hTwo : redCount = 2 := by omega
      subst hTwo
      
      cases hWalk with
      | redShoot h1 hRest =>
        cases hRest with
        | redShoot h2 hTail =>
          cases hTail
          exact redTwo_modSeven h1 h2
    · obtain ⟨smaller, hEq⟩ : ∃ smaller, redCount = smaller + 6 := ⟨redCount - 6, by omega⟩
      subst hEq
      have hSplit : List.replicate (smaller + 6) SegmentStep.shortStep =
          List.replicate 6 SegmentStep.shortStep ++ List.replicate smaller SegmentStep.shortStep := by
        rw [Nat.add_comm]
        exact (List.replicate_append_replicate (n := 6) (m := smaller) (a := SegmentStep.shortStep)).symm
      rw [hSplit] at hWalk
      obtain ⟨middle, hSix, hTail⟩ := WalksTo.split_append hWalk
      have hPres := redSix_preserves_modSeven hSix
      have hTailMod := ih smaller (by omega) middle bearer (by omega) hTail
      omega

/-- Every green run of the limb shape has even length. -/
def EveryGreenRunEven (limbShape : LimbShape) : Prop :=
  ∀ run, run ∈ limbShape → run.stepKind = SegmentStep.longStep → run.runLength % 2 = 0

/-- Total number of red shoots in a limb shape. -/
def shapeRedCount : LimbShape → Nat
  | [] => 0
  | ⟨SegmentStep.shortStep, redCount⟩ :: rest => redCount + shapeRedCount rest
  | ⟨SegmentStep.longStep, _⟩ :: rest => shapeRedCount rest

/-- Remainder modulo 7 after `count` red shoots, as an affine residue map. -/
def redRemainderModSeven : Nat → Nat → Nat
  | 0, node => node % 7
  | count + 1, node => redRemainderModSeven count ((3 * node + 2) % 7)

theorem redRemainderModSeven_zero (node : Nat) :
    redRemainderModSeven 0 node = node % 7 := rfl

theorem redRemainderModSeven_succ (count node : Nat) :
    redRemainderModSeven (count + 1) node =
      redRemainderModSeven count ((3 * node + 2) % 7) := rfl

/-- The red remainder map depends only on the input remainder. -/
theorem redRemainderModSeven_congr :
    ∀ (count node other : Nat), node % 7 = other % 7 →
      redRemainderModSeven count node = redRemainderModSeven count other := by
  intro count
  induction count with
  | zero =>
    intro node other h
    simpa [redRemainderModSeven] using h
  | succ count ih =>
    intro node other h
    have hStep : (3 * node + 2) % 7 = (3 * other + 2) % 7 := by
      have := affine_mod_congr (modulus := 7) (slope := 3) (intercept := 2) h
      exact this
    have hLeft := ih ((3 * node + 2) % 7) (3 * node + 2) (by simp)
    have hRight := ih ((3 * other + 2) % 7) (3 * other + 2) (by simp)
    have hMid := ih (3 * node + 2) (3 * other + 2) hStep
    simp [redRemainderModSeven]
    rw [hLeft, hMid, ← hRight]


theorem redRemainderModSeven_lt (count node : Nat) :
    redRemainderModSeven count node % 7 = redRemainderModSeven count node := by
  induction count generalizing node with
  | zero => simp [redRemainderModSeven]
  | succ count ih =>
    simpa [redRemainderModSeven] using ih ((3 * node + 2) % 7)

/-- A red run leaves the remainder given by the red remainder map. -/
theorem redRun_remainder_modSeven :
    ∀ (redCount node bearer : Nat),
      WalksTo (List.replicate redCount SegmentStep.shortStep) node bearer →
      bearer % 7 = redRemainderModSeven redCount node := by
  intro redCount
  induction redCount with
  | zero =>
    intro node bearer hWalk
    have hEnd := walk_nil_eq hWalk
    simp [redRemainderModSeven, hEnd]
  | succ redCount ih =>
    intro node bearer hWalk
    obtain ⟨nextNode, hRed, hRest⟩ := redRun_succ_step hWalk
    have hStep := redShoot_modSeven hRed
    have hTail := ih nextNode bearer hRest
    have hCong := redRemainderModSeven_congr redCount nextNode ((3 * node + 2) % 7) (by
      simpa [Nat.mod_mod] using hStep)
    rw [hTail, hCong, redRemainderModSeven_succ]

/-- Six red shoots in the remainder map preserve the remainder. -/
theorem redRemainderModSeven_add_six :
    ∀ (count node : Nat),
      redRemainderModSeven (count + 6) node = redRemainderModSeven count node := by
  intro count
  induction count with
  | zero =>
    intro node
    -- unfold six steps
    simp [redRemainderModSeven]
    omega
  | succ count ih =>
    intro node
    rw [show count + 1 + 6 = (count + 6) + 1 by omega]
    simp [redRemainderModSeven]
    exact ih _

theorem redRemainderModSeven_two (node : Nat) :
    redRemainderModSeven 2 node = (2 * node + 1) % 7 := by
  simp [redRemainderModSeven]
  omega

/-- If the red count leaves remainder 2 modulo 6, the red remainder map acts as two red shoots. -/
theorem redRemainderModSeven_twoModSix :
    ∀ (redCount node : Nat), redCount % 6 = 2 →
      redRemainderModSeven redCount node = (2 * node + 1) % 7 := by
  intro redCount
  induction redCount using Nat.strongRecOn with
  | ind redCount ih =>
    intro node hMod
    by_cases hSmall : redCount < 6
    · have hTwo : redCount = 2 := by omega
      subst hTwo
      exact redRemainderModSeven_two node
    · obtain ⟨smaller, hEq⟩ : ∃ smaller, redCount = smaller + 6 := ⟨redCount - 6, by omega⟩
      subst hEq
      have hSmaller : smaller % 6 = 2 := by omega
      rw [redRemainderModSeven_add_six]
      exact ih smaller (by omega) node hSmaller

/-- If every green run is even, the bearer remainder modulo 7 is the red remainder map
of the starting seed, counted over all red shoots. -/
theorem evenGreenShape_bearer_modSeven :
    ∀ (limbShape : LimbShape) (startingSeed bearer : Nat),
      EveryGreenRunEven limbShape →
      WalksTo (expandRunBlocks limbShape) startingSeed bearer →
      bearer % 7 = redRemainderModSeven (shapeRedCount limbShape) startingSeed := by
  intro limbShape
  induction limbShape with
  | nil =>
    intro startingSeed bearer _ hWalk
    have hEnd := walk_nil_eq hWalk
    simp [shapeRedCount, redRemainderModSeven, hEnd]
  | cons run rest ih =>
    intro startingSeed bearer hEven hWalk
    obtain ⟨shoot, runLength⟩ := run
    have hEvenRest : EveryGreenRunEven rest := by
      intro r hr hGreen
      exact hEven r (List.mem_cons_of_mem _ hr) hGreen
    cases shoot with
    | longStep =>
      have hRunEven : runLength % 2 = 0 :=
        hEven ⟨SegmentStep.longStep, runLength⟩ (by simp) rfl
      simp [expandRunBlocks] at hWalk
      obtain ⟨middle, hGreen, hRest⟩ := WalksTo.split_append hWalk
      have hPres := evenGreenRun_preserves_modSeven runLength startingSeed middle hRunEven hGreen
      have hTail := ih middle bearer hEvenRest hRest
      have hCong := redRemainderModSeven_congr (shapeRedCount rest) middle startingSeed hPres
      simpa [shapeRedCount] using hTail.trans hCong
    | shortStep =>
      simp [expandRunBlocks] at hWalk
      obtain ⟨middle, hRedRun, hRest⟩ := WalksTo.split_append hWalk
      have hTail := ih middle bearer hEvenRest hRest
      have hRedRem := redRun_remainder_modSeven runLength startingSeed middle hRedRun
      -- bearer % 7 = redRemainder (shapeRedCount rest) middle
      -- = redRemainder (shapeRedCount rest) (redRemainder runLength startingSeed)
      -- = redRemainder (runLength + shapeRedCount rest) startingSeed
      have hCong := redRemainderModSeven_congr (shapeRedCount rest) middle
        (redRemainderModSeven runLength startingSeed) (by
          rw [redRemainderModSeven_lt]
          exact hRedRem)
      have hAdd : ∀ (front back node : Nat),
          redRemainderModSeven back (redRemainderModSeven front node) =
            redRemainderModSeven (front + back) node := by
        intro front
        induction front with
        | zero =>
          intro back node
          have hCong0 := redRemainderModSeven_congr back (node % 7) node (by simp)
          simpa [redRemainderModSeven] using hCong0
        | succ front ihFront =>
          intro back node
          simp [redRemainderModSeven]
          rw [ihFront]
          rw [show front + 1 + back = (front + back) + 1 by omega]
          simp [redRemainderModSeven]
      rw [hTail, hCong, hAdd]
      simp [shapeRedCount]

/-- If every green run is even and the total red count leaves remainder 2 modulo 6,
the planted seed is the starting seed plus 5, modulo 7. -/
theorem modSeven_family_planted (limbShape : LimbShape)
    {startingSeed bearer : Nat}
    (hGreen : EveryGreenRunEven limbShape)
    (hRed : shapeRedCount limbShape % 6 = 2)
    (hWalk : WalksTo (expandRunBlocks limbShape) startingSeed bearer) :
    planting bearer % 7 = (startingSeed + 5) % 7 := by
  have hMod := evenGreenShape_bearer_modSeven limbShape startingSeed bearer hGreen hWalk
  have hTwo := redRemainderModSeven_twoModSix (shapeRedCount limbShape) startingSeed hRed
  have hBearer : bearer % 7 = (2 * startingSeed + 1) % 7 := by
    rw [hMod, hTwo]
  unfold planting
  have hPlant : (4 * bearer + 1) % 7 = (4 * (bearer % 7) + 1) % 7 := by
    have := affine_mod_congr (modulus := 7) (slope := 4) (intercept := 1)
      (current := bearer) (node := bearer % 7) (by simp)
    exact this
  rw [hPlant, hBearer]
  have hSub := affine_mod_congr (modulus := 7) (slope := 4) (intercept := 1)
    (current := (2 * startingSeed + 1) % 7) (node := 2 * startingSeed + 1) (by simp)
  rw [hSub]
  omega

/-- The mod-7 family is sealed: every green run even, total red count 2 modulo 6. -/
theorem modSeven_family_sealed (limbShape : LimbShape)
    (hGreen : EveryGreenRunEven limbShape)
    (hRed : shapeRedCount limbShape % 6 = 2) :
    VineTipSealed limbShape := by
  intro startingSeed bearer hWalk hPlant
  have hMod := modSeven_family_planted limbShape hGreen hRed hWalk
  rw [hPlant] at hMod
  omega

/-- `G2R2` is sealed by the mod-7 rule as well. -/
theorem greenTwo_redTwo_sealed_modSeven :
    VineTipSealed [greenRun 2, redRun 2] := by
  apply modSeven_family_sealed
  · intro run hMem hKind
    simp [greenRun] at hMem
    rcases hMem with h | h
    · subst h
      decide
    · subst h
      simp [redRun] at hKind
  · decide

/-! ## A finite list of primes leaves some slopes untouched -/

/-- Slope of the one-segment green path of length `greenCount`, after planting:
`2^(greenCount + 3) - 3`. For `G_g`, the shoot growth is `2^(2*g)`? 
`G_g` has doublings `2*g`, shoot growth `2^(2*g)`, planted growth `2^(2*g+2)`, division `3^g`.
Here we use the simpler family `2^(greenCount + 3) - 3`, which is the slope of `G_(greenCount+1)`? 
We record the arithmetic family directly. -/
def greenSlopeFamily (greenCount : Nat) : Nat := 2 ^ (greenCount + 3) - 3

theorem greenSlopeFamily_succ (greenCount : Nat) :
    greenSlopeFamily (greenCount + 1) = 2 * greenSlopeFamily greenCount + 3 := by
  unfold greenSlopeFamily
  have hPow : 2 ^ (greenCount + 1 + 3) = 2 * 2 ^ (greenCount + 3) := by
    rw [show greenCount + 1 + 3 = (greenCount + 3) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  rw [hPow]
  have hGe : 3 ≤ 2 ^ (greenCount + 3) := by
    have : 2 ^ 3 ≤ 2 ^ (greenCount + 3) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  omega

/-- The slope family is never divisible by 3. -/
theorem greenSlopeFamily_not_div_three (greenCount : Nat) :
    greenSlopeFamily greenCount % 3 ≠ 0 := by
  unfold greenSlopeFamily
  have hPow : 2 ^ (greenCount + 3) % 3 = 2 ∨ 2 ^ (greenCount + 3) % 3 = 1 := by
    -- 2^n mod 3 alternates
    induction greenCount with
    | zero => decide
    | succ greenCount ih =>
      rw [show greenCount + 1 + 3 = (greenCount + 3) + 1 by omega, Nat.pow_succ]
      omega
  have hGe : 3 ≤ 2 ^ (greenCount + 3) := by
    have : 2 ^ 3 ≤ 2 ^ (greenCount + 3) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  omega

/-- Consecutive members of the slope family are coprime: a common divisor divides 3,
but 3 divides neither. -/
theorem greenSlopeFamily_consecutive_common_divisor
    {greenCount divisor : Nat}
    (hDivisor : divisor ≥ 2)
    (hLeft : divisor ∣ greenSlopeFamily greenCount)
    (hRight : divisor ∣ greenSlopeFamily (greenCount + 1)) :
    False := by
  have hSucc := greenSlopeFamily_succ greenCount
  have hThree : divisor ∣ 3 := by
    have hTwo : divisor ∣ 2 * greenSlopeFamily greenCount :=
      Nat.dvd_trans hLeft (Nat.dvd_mul_left _ 2)
    have hSum : divisor ∣ 2 * greenSlopeFamily greenCount + 3 := by
      simpa [hSucc] using hRight
    exact (Nat.dvd_add_iff_right hTwo).mpr hSum
  have hDivisorLe : divisor ≤ 3 := Nat.le_of_dvd (by decide) hThree
  have hCases : divisor = 2 ∨ divisor = 3 := by omega
  rcases hCases with hTwo | hThreeEq
  · subst hTwo
    have hOdd : greenSlopeFamily greenCount % 2 = 1 := by
      unfold greenSlopeFamily
      have hGe : 3 ≤ 2 ^ (greenCount + 3) := by
        have : 2 ^ 3 ≤ 2 ^ (greenCount + 3) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hEven : 2 ^ (greenCount + 3) % 2 = 0 := by
        have : greenCount + 3 ≥ 1 := by omega
        have hSplit : 2 ^ (greenCount + 3) = 2 * 2 ^ (greenCount + 2) := by
          rw [show greenCount + 3 = (greenCount + 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        rw [hSplit]
        exact Nat.mul_mod_right 2 _
      omega
    have : greenSlopeFamily greenCount % 2 = 0 := Nat.mod_eq_zero_of_dvd hLeft
    omega
  · subst hThreeEq
    have := greenSlopeFamily_not_div_three greenCount
    have : greenSlopeFamily greenCount % 3 = 0 := Nat.mod_eq_zero_of_dvd hLeft
    omega

/-- Product of a list of natural numbers. -/
def listProduct : List Nat → Nat
  | [] => 1
  | head :: tail => head * listProduct tail

theorem listProduct_pos {divisors : List Nat}
    (hPos : ∀ divisor, divisor ∈ divisors → divisor ≥ 1) :
    listProduct divisors ≥ 1 := by
  induction divisors with
  | nil => decide
  | cons head tail ih =>
    have hHead : head ≥ 1 := hPos head (by simp)
    have hTail : listProduct tail ≥ 1 := ih (fun d hd => hPos d (by simp [hd]))
    exact Nat.mul_le_mul hHead hTail

theorem dvd_listProduct_of_mem {divisor : Nat} {divisors : List Nat}
    (hMem : divisor ∈ divisors) :
    divisor ∣ listProduct divisors := by
  induction divisors with
  | nil => cases hMem
  | cons head tail ih =>
    simp at hMem
    rcases hMem with hEq | hTail
    · subst hEq
      exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih hTail) (Nat.dvd_mul_left _ _)

/-- If every listed divisor is odd, their product is odd. -/
theorem listProduct_odd {divisors : List Nat}
    (hOdd : ∀ divisor, divisor ∈ divisors → divisor % 2 = 1) :
    listProduct divisors % 2 = 1 := by
  induction divisors with
  | nil => decide
  | cons head tail ih =>
    have hHead : head % 2 = 1 := hOdd head (by simp)
    have hTail : listProduct tail % 2 = 1 := ih (fun d hd => hOdd d (by simp [hd]))
    simp [listProduct, Nat.mul_mod, hHead, hTail]

/-- A power of two is never divisible by an odd modulus greater than 1. -/
theorem powerTwo_mod_odd_ne_zero {exponent modulus : Nat}
    (hOdd : modulus % 2 = 1) (hMod : modulus ≥ 3) :
    2 ^ exponent % modulus ≠ 0 := by
  intro hZero
  have hDvd : modulus ∣ 2 ^ exponent := Nat.dvd_of_mod_eq_zero hZero
  have hCop : Nat.Coprime modulus 2 := by
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.gcd_eq_one_iff.mpr
    intro c hcM hc2
    have hcLe : c ≤ 2 := Nat.le_of_dvd (by decide) hc2
    have hcPos : c ≥ 1 := Nat.pos_of_dvd_of_pos hc2 (by decide)
    have hCases : c = 1 ∨ c = 2 := by omega
    rcases hCases with h | h
    · exact h
    · subst h
      have : modulus % 2 = 0 := Nat.mod_eq_zero_of_dvd hcM
      omega
  have hCopPow : Nat.Coprime modulus (2 ^ exponent) := hCop.pow_right exponent
  have hOne : modulus = 1 := Nat.Coprime.eq_one_of_dvd hCopPow hDvd
  omega

theorem dvd_sub_of_mod_eq {modulus left right : Nat}
    (hEq : left % modulus = right % modulus) (hLe : right ≤ left) :
    modulus ∣ left - right := by
  refine ⟨left / modulus - right / modulus, ?_⟩
  have hLeft := Nat.mod_add_div left modulus
  have hRight := Nat.mod_add_div right modulus
  have hMul : modulus * (left / modulus - right / modulus) =
      modulus * (left / modulus) - modulus * (right / modulus) := by
    rw [Nat.mul_sub_left_distrib]
  rw [hMul]
  omega

theorem exists_power_eq_one_mod
    {base modulus : Nat}
    (hMod : modulus ≥ 1)
    (hCop : Nat.Coprime modulus base) :
    ∃ exponent, exponent ≥ 1 ∧ base ^ exponent % modulus = 1 % modulus := by
  by_cases hBase : base = 0
  · subst hBase
    have hOne : modulus = 1 := by
      rw [Nat.coprime_iff_gcd_eq_one] at hCop
      simpa using hCop
    subst hOne
    exact ⟨1, by decide, by decide⟩
  · have hBasePos : base ≥ 1 := by omega
    let residues := (List.range (modulus + 1)).map (fun exponent => base ^ exponent % modulus)
    have hSubset : residues ⊆ List.range modulus := by
      intro value hMem
      obtain ⟨exponent, _, hEq⟩ := List.mem_map.mp hMem
      have hLt : base ^ exponent % modulus < modulus := Nat.mod_lt _ hMod
      have : value < modulus := by
        rw [← hEq]
        exact hLt
      exact List.mem_range.mpr this
    have hDup : ∃ left right, left < right ∧ right < modulus + 1 ∧
        base ^ left % modulus = base ^ right % modulus := by
      apply Classical.byContradiction
      intro hNone
      have hNodup : residues.Nodup := by
        rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
        intro i j hi hj hij
        intro hEq
        apply hNone
        have hj' : j < modulus + 1 := by
          simpa [residues] using hj
        refine ⟨i, j, hij, hj', ?_⟩
        have hGetI : residues[i] = base ^ i % modulus := by
          simp [residues]
        have hGetJ : residues[j] = base ^ j % modulus := by
          simp [residues]
        rw [← hGetI, ← hGetJ, hEq]
      have hLe := List.Nodup.length_le_of_subset hNodup hSubset
      have hLen : residues.length = modulus + 1 := by simp [residues]
      simp [List.length_range] at hLe
      omega
    obtain ⟨left, right, hLt, _, hEq⟩ := hDup
    let exponent := right - left
    have hExpPos : exponent ≥ 1 := by omega
    have hPow : base ^ right = base ^ exponent * base ^ left := by
      have hLe : left ≤ right := Nat.le_of_lt hLt
      simpa [exponent] using (Nat.pow_sub_mul_pow base hLe).symm
    have hOne : 1 ≤ base ^ exponent :=
      Nat.succ_le_of_lt (Nat.pow_pos (by omega))
    have hLePow : base ^ left ≤ base ^ right := by
      rw [hPow]
      exact Nat.le_mul_of_pos_left _ hOne
    have hDiff : modulus ∣ base ^ right - base ^ left :=
      dvd_sub_of_mod_eq hEq.symm hLePow
    have hFactor : base ^ right - base ^ left = base ^ left * (base ^ exponent - 1) := by
      rw [hPow, Nat.mul_comm (base ^ exponent), Nat.mul_sub_left_distrib, Nat.mul_one]
    rw [hFactor] at hDiff
    have hCopPow : Nat.Coprime modulus (base ^ left) := hCop.pow_right left
    have hCancel : modulus ∣ base ^ exponent - 1 :=
      Nat.Coprime.dvd_of_dvd_mul_right hCopPow (by
        simpa [Nat.mul_comm] using hDiff)
    refine ⟨exponent, hExpPos, ?_⟩
    have hMod0 : (base ^ exponent - 1) % modulus = 0 := Nat.mod_eq_zero_of_dvd hCancel
    have hSplit : base ^ exponent = (base ^ exponent - 1) + 1 := by omega
    rw [hSplit, Nat.add_mod, hMod0]
    simp


/-- Slope of the one-segment green stand `G_greenCount`, after planting. -/
def greenStandSlope (greenCount : Nat) : Nat :=
  2 ^ (2 * greenCount + 2) - 3 ^ greenCount

theorem greenStandSlope_pos (greenCount : Nat) :
    3 ^ greenCount < 2 ^ (2 * greenCount + 2) := by
  induction greenCount with
  | zero => decide
  | succ greenCount ih =>
    have hPow : 2 ^ (2 * (greenCount + 1) + 2) = 4 * 2 ^ (2 * greenCount + 2) := by
      rw [show 2 * (greenCount + 1) + 2 = (2 * greenCount + 2) + 2 by omega, Nat.pow_add]
      simp [Nat.mul_comm]
    have hThree : 3 ^ (greenCount + 1) = 3 * 3 ^ greenCount := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hPow, hThree]
    have : 3 * 3 ^ greenCount < 4 * 2 ^ (2 * greenCount + 2) := by
      have h1 : 3 * 3 ^ greenCount < 3 * 2 ^ (2 * greenCount + 2) :=
        Nat.mul_lt_mul_of_pos_left ih (by decide)
      have h2 : 3 * 2 ^ (2 * greenCount + 2) < 4 * 2 ^ (2 * greenCount + 2) := by
        have hp : 0 < 2 ^ (2 * greenCount + 2) := Nat.pow_pos (by decide)
        omega
      omega
    exact this

theorem coprime_two_of_odd {modulus : Nat} (hOdd : modulus % 2 = 1) :
    Nat.Coprime modulus 2 := by
  rw [Nat.coprime_iff_gcd_eq_one]
  apply Nat.gcd_eq_one_iff.mpr
  intro c hcM hc2
  have hcLe : c ≤ 2 := Nat.le_of_dvd (by decide) hc2
  have hcPos : c ≥ 1 := Nat.pos_of_dvd_of_pos hc2 (by decide)
  have hCases : c = 1 ∨ c = 2 := by omega
  rcases hCases with h | h
  · exact h
  · subst h
    have : modulus % 2 = 0 := Nat.mod_eq_zero_of_dvd hcM
    omega

theorem coprime_three_of_not_dvd {modulus : Nat} (hNot : modulus % 3 ≠ 0) :
    Nat.Coprime modulus 3 := by
  rw [Nat.coprime_iff_gcd_eq_one]
  apply Nat.gcd_eq_one_iff.mpr
  intro c hcM hc3
  have hcLe : c ≤ 3 := Nat.le_of_dvd (by decide) hc3
  have hcPos : c ≥ 1 := Nat.pos_of_dvd_of_pos hc3 (by decide)
  have hCases : c = 1 ∨ c = 2 ∨ c = 3 := by omega
  rcases hCases with h | h | h
  · exact h
  · subst h
    -- 2 divides 3? no
    have : 3 % 2 = 0 := Nat.mod_eq_zero_of_dvd hc3
    omega
  · subst h
    have : modulus % 3 = 0 := Nat.mod_eq_zero_of_dvd hcM
    omega


theorem mul_mod_congr {modulus left left' right right' : Nat}
    (hLeft : left % modulus = left' % modulus)
    (hRight : right % modulus = right' % modulus) :
    (left * right) % modulus = (left' * right') % modulus := by
  have hL : (left * right) % modulus = (left % modulus * (right % modulus)) % modulus := Nat.mul_mod _ _ _
  have hR : (left' * right') % modulus = (left' % modulus * (right' % modulus)) % modulus := Nat.mul_mod _ _ _
  rw [hL, hR, hLeft, hRight]

theorem mod_eq_of_dvd_sub {modulus left right : Nat}
    (hDvd : modulus ∣ left - right) (hLe : right ≤ left) :
    left % modulus = right % modulus := by
  obtain ⟨k, hk⟩ := hDvd
  have hSum : left = right + modulus * k := by omega
  rw [hSum, Nat.add_mul_mod_self_left]

theorem mod_eq_of_add_one_mod_eq_four {modulus value : Nat}
    (h : (value + 1) % modulus = 4 % modulus) :
    value % modulus = 3 % modulus := by
  by_cases hLe : 3 ≤ value
  · have hDiff : modulus ∣ (value + 1) - 4 := dvd_sub_of_mod_eq h (by omega)
    have hEq : (value + 1) - 4 = value - 3 := by omega
    rw [hEq] at hDiff
    exact mod_eq_of_dvd_sub hDiff hLe
  · have hDiff : modulus ∣ 4 - (value + 1) := dvd_sub_of_mod_eq h.symm (by omega)
    have hEq : 4 - (value + 1) = 3 - value := by omega
    rw [hEq] at hDiff
    exact (mod_eq_of_dvd_sub hDiff (by omega)).symm

theorem greenStandSlope_mod_three_of_orders
    {greenCount modulus : Nat}
    (hTwo : 2 ^ greenCount % modulus = 1 % modulus)
    (hThree : 3 ^ greenCount % modulus = 1 % modulus) :
    greenStandSlope greenCount % modulus = 3 % modulus := by
  have hPow : 2 ^ (2 * greenCount + 2) = 4 * (2 ^ greenCount * 2 ^ greenCount) := by
    rw [show 2 * greenCount + 2 = greenCount + greenCount + 2 by omega]
    rw [Nat.pow_add, Nat.pow_add]
    simp [Nat.mul_comm, Nat.mul_assoc]
  have hProd : (2 ^ greenCount * 2 ^ greenCount) % modulus = (1 * 1) % modulus :=
    mul_mod_congr hTwo hTwo
  have hFour : 2 ^ (2 * greenCount + 2) % modulus = 4 % modulus := by
    rw [hPow]
    have := mul_mod_congr (modulus := modulus) (left := 4) (left' := 4)
      (right := 2 ^ greenCount * 2 ^ greenCount) (right' := 1 * 1) rfl hProd
    simpa using this
  have hPos := greenStandSlope_pos greenCount
  unfold greenStandSlope
  have hSum : (2 ^ (2 * greenCount + 2) - 3 ^ greenCount) + 3 ^ greenCount =
      2 ^ (2 * greenCount + 2) := by omega
  have hAdd : ((2 ^ (2 * greenCount + 2) - 3 ^ greenCount) + 3 ^ greenCount) % modulus =
      ((2 ^ (2 * greenCount + 2) - 3 ^ greenCount) + 1) % modulus := by
    have hL := Nat.add_mod (2 ^ (2 * greenCount + 2) - 3 ^ greenCount) (3 ^ greenCount) modulus
    have hR := Nat.add_mod (2 ^ (2 * greenCount + 2) - 3 ^ greenCount) 1 modulus
    rw [hL, hR, hThree]
  have hTarget : ((2 ^ (2 * greenCount + 2) - 3 ^ greenCount) + 1) % modulus = 4 % modulus := by
    rw [← hAdd, hSum, hFour]
  exact mod_eq_of_add_one_mod_eq_four hTarget




theorem listProduct_not_div_three {divisors : List Nat}
    (hNot : ∀ divisor, divisor ∈ divisors → divisor % 3 ≠ 0) :
    listProduct divisors % 3 ≠ 0 := by
  induction divisors with
  | nil => decide
  | cons head tail ih =>
    have hHead : head % 3 ≠ 0 := hNot head (by simp)
    have hTail : listProduct tail % 3 ≠ 0 := ih (fun d hd => hNot d (by simp [hd]))
    simp [listProduct, Nat.mul_mod]
    have hHeadCases : head % 3 = 1 ∨ head % 3 = 2 := by omega
    have hTailCases : listProduct tail % 3 = 1 ∨ listProduct tail % 3 = 2 := by omega
    rcases hHeadCases with h1 | h1 <;> rcases hTailCases with h2 | h2 <;> simp [h1, h2]


theorem pow_mod_eq_one {base exponent modulus : Nat}
    (hMod : modulus ≥ 1)
    (h : base % modulus = 1 % modulus) :
    base ^ exponent % modulus = 1 % modulus := by
  induction exponent with
  | zero => simp
  | succ exponent ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih, h]
    have hOne : 1 % modulus = 1 ∨ modulus = 1 := by
      by_cases hM : modulus = 1
      · exact Or.inr hM
      · left
        exact Nat.mod_eq_of_lt (by omega)
    rcases hOne with h1 | h1
    · simp [h1]
    · subst h1
      simp

theorem power_mul_eq_one_mod {base left right modulus : Nat}
    (hMod : modulus ≥ 1)
    (hLeft : base ^ left % modulus = 1 % modulus) :
    base ^ (left * right) % modulus = 1 % modulus := by
  rw [Nat.pow_mul]
  exact pow_mod_eq_one hMod hLeft



theorem three_pow_odd (greenCount : Nat) : 3 ^ greenCount % 2 = 1 := by
  induction greenCount with
  | zero => decide
  | succ greenCount ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]

theorem greenStandSlope_odd (greenCount : Nat) :
    greenStandSlope greenCount % 2 = 1 := by
  have hPos := greenStandSlope_pos greenCount
  unfold greenStandSlope
  have hEven : 2 ^ (2 * greenCount + 2) % 2 = 0 := by
    have hSplit : 2 ^ (2 * greenCount + 2) = 2 * 2 ^ (2 * greenCount + 1) := by
      rw [show 2 * greenCount + 2 = (2 * greenCount + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    rw [hSplit]
    exact Nat.mul_mod_right 2 _
  have hOdd := three_pow_odd greenCount
  omega

theorem greenStandSlope_not_div_three {greenCount : Nat} (hPosCount : greenCount ≥ 1) :
    greenStandSlope greenCount % 3 ≠ 0 := by
  have hPos := greenStandSlope_pos greenCount
  unfold greenStandSlope
  have hThree : 3 ^ greenCount % 3 = 0 := by
    have hSplit : 3 ^ greenCount = 3 * 3 ^ (greenCount - 1) := by
      conv => lhs; rw [show greenCount = (greenCount - 1) + 1 by omega]
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hSplit]
    exact Nat.mul_mod_right 3 _
  have hTwo : 2 ^ (2 * greenCount + 2) % 3 = 1 := by
    have hEq : 2 ^ (2 * greenCount + 2) = 4 ^ (greenCount + 1) := by
      rw [show 2 * greenCount + 2 = 2 * (greenCount + 1) by omega, Nat.pow_mul]
    rw [hEq]
    exact pow_mod_eq_one (by decide) (by decide)
  omega



def survivingDivisors (divisors : List Nat) : List Nat :=
  divisors.filter (fun divisor => divisor % 2 = 1 && divisor % 3 ≠ 0)

theorem mem_survivingDivisors {divisor : Nat} {divisors : List Nat} :
    divisor ∈ survivingDivisors divisors ↔
      divisor ∈ divisors ∧ divisor % 2 = 1 ∧ divisor % 3 ≠ 0 := by
  simp [survivingDivisors, List.mem_filter]

theorem divisor_dvd_two_or_three_of_not_surviving
    {divisor : Nat} (_hGe : divisor ≥ 2)
    (hNot : ¬ (divisor % 2 = 1 ∧ divisor % 3 ≠ 0)) :
    2 ∣ divisor ∨ 3 ∣ divisor := by
  by_cases hEven : divisor % 2 = 0
  · left
    exact Nat.dvd_of_mod_eq_zero hEven
  · right
    have hOdd : divisor % 2 = 1 := by omega
    have hThree : divisor % 3 = 0 := by
      by_cases h : divisor % 3 = 0
      · exact h
      · exact False.elim (hNot ⟨hOdd, h⟩)
    exact Nat.dvd_of_mod_eq_zero hThree

theorem finite_divisors_miss_some_greenStandSlope
    (divisors : List Nat)
    (hGe : ∀ divisor, divisor ∈ divisors → divisor ≥ 2) :
    ∃ greenCount, greenCount ≥ 1 ∧
      ∀ divisor, divisor ∈ divisors → ¬ divisor ∣ greenStandSlope greenCount := by
  let survivors := survivingDivisors divisors
  let modulus := listProduct survivors
  have hSurvOdd : ∀ divisor, divisor ∈ survivors → divisor % 2 = 1 := by
    intro divisor hMem
    exact (mem_survivingDivisors.mp hMem).2.1
  have hSurvThree : ∀ divisor, divisor ∈ survivors → divisor % 3 ≠ 0 := by
    intro divisor hMem
    exact (mem_survivingDivisors.mp hMem).2.2
  have hOdd : modulus % 2 = 1 := listProduct_odd hSurvOdd
  have hNotThree : modulus % 3 ≠ 0 := listProduct_not_div_three hSurvThree
  have hModPos : modulus ≥ 1 := by
    apply listProduct_pos
    intro divisor hMem
    have hIn : divisor ∈ divisors := (mem_survivingDivisors.mp hMem).1
    have := hGe divisor hIn
    omega
  have hCopTwo : Nat.Coprime modulus 2 := coprime_two_of_odd hOdd
  have hCopThree : Nat.Coprime modulus 3 := coprime_three_of_not_dvd hNotThree
  obtain ⟨twoExponent, hTwoPos, hTwo⟩ := exists_power_eq_one_mod hModPos hCopTwo
  obtain ⟨threeExponent, hThreePos, hThree⟩ := exists_power_eq_one_mod hModPos hCopThree
  let greenCount := twoExponent * threeExponent
  have hGreenPos : greenCount ≥ 1 := Nat.mul_le_mul hTwoPos hThreePos
  have hTwoPow : 2 ^ greenCount % modulus = 1 % modulus :=
    power_mul_eq_one_mod hModPos hTwo
  have hThreePow : 3 ^ greenCount % modulus = 1 % modulus := by
    have := power_mul_eq_one_mod (base := 3) (left := threeExponent) (right := twoExponent) hModPos hThree
    simpa [greenCount, Nat.mul_comm] using this
  have hSlopeMod : greenStandSlope greenCount % modulus = 3 % modulus :=
    greenStandSlope_mod_three_of_orders hTwoPow hThreePow
  refine ⟨greenCount, hGreenPos, ?_⟩
  intro divisor hMem hDvd
  by_cases hSurv : divisor % 2 = 1 ∧ divisor % 3 ≠ 0
  · have hSurvMem : divisor ∈ survivors := mem_survivingDivisors.mpr ⟨hMem, hSurv⟩
    have hDivMod : divisor ∣ modulus := dvd_listProduct_of_mem hSurvMem
    have hDivSlope : divisor ∣ greenStandSlope greenCount := hDvd
    -- modulus divides? not necessarily divisor divides slope implies relation to 3
    have hSlopeGe : 3 ≤ greenStandSlope greenCount := by
      have hBound : 4 * 3 ^ greenCount ≤ 2 ^ (2 * greenCount + 2) := by
        have hEq : 2 ^ (2 * greenCount + 2) = 4 * 4 ^ greenCount := by
          rw [show 2 * greenCount + 2 = 2 + 2 * greenCount by omega, Nat.pow_add, Nat.pow_mul]
        rw [hEq]
        have hPow : 3 ^ greenCount ≤ 4 ^ greenCount :=
          Nat.pow_le_pow_left (by decide) greenCount
        exact Nat.mul_le_mul_left 4 hPow
      have hPos := greenStandSlope_pos greenCount
      unfold greenStandSlope
      have hThree : 1 ≤ 3 ^ greenCount := Nat.succ_le_of_lt (Nat.pow_pos (by decide))
      omega
    have hDiff : modulus ∣ greenStandSlope greenCount - 3 :=
      dvd_sub_of_mod_eq hSlopeMod hSlopeGe
    have hDivDiff : divisor ∣ greenStandSlope greenCount - 3 :=
      Nat.dvd_trans hDivMod hDiff
    have hDivThree : divisor ∣ 3 := by
      have hSub : divisor ∣ greenStandSlope greenCount - (greenStandSlope greenCount - 3) :=
        Nat.dvd_sub hDvd hDivDiff
      have hEq : greenStandSlope greenCount - (greenStandSlope greenCount - 3) = 3 := by omega
      simpa [hEq] using hSub
    have hLe : divisor ≤ 3 := Nat.le_of_dvd (by decide) hDivThree
    have hCases : divisor = 2 ∨ divisor = 3 := by
      have : divisor ≥ 2 := hGe divisor hMem
      omega
    rcases hCases with hTwoEq | hThreeEq
    · subst hTwoEq
      omega
    · subst hThreeEq
      omega
  · have hDivisorGe : divisor ≥ 2 := hGe divisor hMem
    have hCases := divisor_dvd_two_or_three_of_not_surviving hDivisorGe hSurv
    rcases hCases with hTwoDiv | hThreeDiv
    · have hOddSlope := greenStandSlope_odd greenCount
      have : greenStandSlope greenCount % 2 = 0 := by
        have h2 : 2 ∣ greenStandSlope greenCount := Nat.dvd_trans hTwoDiv hDvd
        exact Nat.mod_eq_zero_of_dvd h2
      omega
    · have hNot := greenStandSlope_not_div_three hGreenPos
      have : greenStandSlope greenCount % 3 = 0 := by
        have h3 : 3 ∣ greenStandSlope greenCount := Nat.dvd_trans hThreeDiv hDvd
        exact Nat.mod_eq_zero_of_dvd h3
      omega



theorem totalDoublings_le_twice_length (word : LimbWord) :
    totalDoublings word ≤ 2 * word.length := by
  induction word with
  | nil => simp [totalDoublings]
  | cons step tail ih =>
    cases step with
    | longStep =>
      change doublingCost SegmentStep.longStep + totalDoublings tail ≤ 2 * (tail.length + 1)
      have hCost : doublingCost SegmentStep.longStep = 2 := rfl
      rw [hCost]
      omega
    | shortStep =>
      change doublingCost SegmentStep.shortStep + totalDoublings tail ≤ 2 * (tail.length + 1)
      have hCost : doublingCost SegmentStep.shortStep = 1 := rfl
      rw [hCost]
      omega

theorem shootOffset_le_four_pow_sub_three_pow (word : LimbWord) :
    shootOffset word ≤ 4 ^ word.length - 3 ^ word.length := by
  induction word with
  | nil => simp [shootOffset]
  | cons shoot rest ih =>
    rw [shootOffset_cons]
    have hD := totalDoublings_le_twice_length rest
    have hPow : 2 ^ totalDoublings rest ≤ 2 ^ (2 * rest.length) :=
      Nat.pow_le_pow_right (by decide) hD
    have hEq : 2 ^ (2 * rest.length) = 4 ^ rest.length := by
      rw [Nat.pow_mul]
    have hRest : 2 ^ totalDoublings rest ≤ 4 ^ rest.length := by omega
    have hLen : (shoot :: rest).length = rest.length + 1 := rfl
    rw [hLen]
    have hFour : 4 ^ (rest.length + 1) = 4 * 4 ^ rest.length := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have hThree : 3 ^ (rest.length + 1) = 3 * 3 ^ rest.length := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hFour, hThree]
    have hSub : 3 ^ rest.length ≤ 4 ^ rest.length := Nat.pow_le_pow_left (by decide) _
    omega


theorem four_pow_succ_lt_twentyfour_nine_pow (length : Nat) (hLength : length ≥ 1) :
    4 ^ (length + 1) < 24 * 9 ^ length := by
  induction length with
  | zero => omega
  | succ length ih =>
    by_cases hZero : length = 0
    · subst hZero
      decide
    · have hPrev : length ≥ 1 := by omega
      have ih' := ih hPrev
      have hL : 4 ^ (length + 1 + 1) = 4 * 4 ^ (length + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have hR : 9 ^ (length + 1) = 9 * 9 ^ length := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hL, hR]
      omega

theorem balanceNumerator_lt_spacing_mul_division
    {word : LimbWord} (hNonempty : word ≠ [])
    {seedSpacing : Nat}
    (hSpacing : 8 * 3 ^ (word.length + 1) ≤ seedSpacing) :
    balanceNumerator word < seedSpacing * pathDivision word := by
  have hLen : word.length ≥ 1 := by
    cases word with
    | nil => cases hNonempty rfl
    | cons _ _ => simp
  have hOff := shootOffset_le_four_pow_sub_three_pow word
  have hDivLe := pathDivision_le_four_shootOffset hNonempty
  unfold balanceNumerator pathDivision
  have hBound : 4 * shootOffset word - 3 ^ word.length ≤ 4 ^ (word.length + 1) := by
    have hFour : 4 ^ (word.length + 1) = 4 * 4 ^ word.length := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have hSub : 3 ^ word.length ≤ 4 ^ word.length := Nat.pow_le_pow_left (by decide) _
    rw [hFour]
    omega
  have hSmall := four_pow_succ_lt_twentyfour_nine_pow word.length hLen
  have hNine : 9 ^ word.length = 3 ^ word.length * 3 ^ word.length := by
    rw [show 9 = 3 * 3 by decide, Nat.mul_pow]
  have hSpace : 24 * 9 ^ word.length ≤ seedSpacing * 3 ^ word.length := by
    have h24 : 8 * 3 ^ (word.length + 1) = 24 * 3 ^ word.length := by
      rw [Nat.pow_succ]
      omega
    have : 24 * 3 ^ word.length ≤ seedSpacing := by
      simpa [h24] using hSpacing
    have := Nat.mul_le_mul_right (3 ^ word.length) this
    -- 24 * 3^s * 3^s = 24 * 9^s
    rw [hNine]
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using this
  omega



theorem balanceNumerator_pos {word : LimbWord} (hNonempty : word ≠ []) :
    balanceNumerator word ≥ 1 := by
  induction word with
  | nil => cases hNonempty rfl
  | cons shoot rest ih =>
    by_cases hRest : rest = []
    · subst hRest
      cases shoot with
      | longStep => decide
      | shortStep => decide
    · have ih' := ih hRest
      have hLe := pathDivision_le_four_shootOffset hRest
      -- K cons = 4 * shootGrowth rest + 3 * K rest
      have hOffset := shootOffset_cons shoot rest
      unfold balanceNumerator pathDivision at *
      rw [hOffset]
      have hLen : (shoot :: rest).length = rest.length + 1 := rfl
      rw [hLen, Nat.pow_succ, Nat.mul_comm]
      have hGrowth : shootGrowth rest = 2 ^ totalDoublings rest := rfl
      -- 4 * (2^D + 3 offset) - 3 * division = 4*2^D + 3*(4 offset - division)
      have hDivRest : 3 ^ rest.length ≤ 4 * shootOffset rest := hLe
      omega



/-- If the first matching seed is below `division * seedSpacing`, and the row gap satisfies
the planting equation, then that row gap is strictly smaller than the outgrowing slope. -/
theorem first_matching_rowGap_lt_slope
    {word : LimbWord} {seedSpacing seed rowGap : Nat}
    (hOut : pathDivision word < plantedGrowth word)
    (hSeed : seed < pathDivision word * seedSpacing)
    (hEq : seedSpacing * pathDivision word * rowGap + balanceNumerator word =
      outgrowingSlope word * seed) :
    rowGap < outgrowingSlope word := by
  have hSlopePos : 0 < outgrowingSlope word := by
    unfold outgrowingSlope
    omega
  have hMul : outgrowingSlope word * seed <
      outgrowingSlope word * (pathDivision word * seedSpacing) :=
    Nat.mul_lt_mul_of_pos_left hSeed hSlopePos
  have hLt : seedSpacing * pathDivision word * rowGap <
      outgrowingSlope word * (pathDivision word * seedSpacing) := by
    omega
  have hPos : 0 < seedSpacing * pathDivision word := by
    by_cases hS : seedSpacing = 0
    · subst hS
      simp at hSeed
    · have hSp : 0 < seedSpacing := by omega
      have hDiv : 0 < pathDivision word := Nat.pow_pos (by decide)
      exact Nat.mul_pos hSp hDiv
  have hRearr : outgrowingSlope word * (pathDivision word * seedSpacing) =
      seedSpacing * pathDivision word * outgrowingSlope word := by
    simp [Nat.mul_comm, Nat.mul_left_comm]
  rw [hRearr] at hLt
  exact Nat.lt_of_mul_lt_mul_left hLt

/-- Later matching candidates add a positive multiple of the outgrowing slope,
so if the first matching row gap is positive or the slope is positive, later gaps are positive.
If the first gap is zero, later gaps are at least the slope. -/
theorem later_matching_rowGap_pos
    {slope firstGap step laterGap : Nat}
    (hSlope : slope ≥ 1)
    (hStep : step ≥ 1)
    (hLater : laterGap = firstGap + step * slope) :
    laterGap ≥ 1 := by
  have : step * slope ≥ 1 := Nat.mul_le_mul hStep hSlope
  omega



theorem shrinking_planted_lt_starting
    {word : LimbWord} {startingSeed bearer : Nat}
    (hNonempty : word ≠ [])
    (hShrink : plantedGrowth word < pathDivision word)
    (hWalk : WalksTo word startingSeed bearer)
    (hSeedPos : startingSeed ≥ 1) :
    planting bearer < startingSeed := by
  have hEq := walksTo_planting_equation hNonempty hWalk
  have hK := balanceNumerator_pos hNonempty
  -- division * planted + K = G * seed
  -- division * planted = G * seed - K < division * seed
  have hLt : pathDivision word * planting bearer < pathDivision word * startingSeed := by
    have hG : plantedGrowth word * startingSeed ≤ (pathDivision word - 1) * startingSeed :=
      Nat.mul_le_mul_right startingSeed (by omega)
    have hExpand : (pathDivision word - 1) * startingSeed =
        pathDivision word * startingSeed - startingSeed := by
      rw [Nat.sub_mul]
      simp
    omega
  exact Nat.lt_of_mul_lt_mul_left hLt



def powerSum (base other : Nat) : Nat → Nat
  | 0 => 0
  | count + 1 => other ^ count + base * powerSum base other count

theorem powerSum_nine_four_mod_five :
    ∀ count, count ≥ 1 →
      powerSum 9 4 count % 5 = (count * 4 ^ (count - 1)) % 5 := by
  intro count
  induction count with
  | zero => intro h; omega
  | succ count ih =>
    intro _
    change (4 ^ count + 9 * powerSum 9 4 count) % 5 = ((count + 1) * 4 ^ count) % 5
    by_cases hC : count = 0
    · subst hC
      decide
    · have hCount : count ≥ 1 := by omega
      have ih' := ih hCount
      have hNine : 9 % 5 = 4 := by decide
      have hMul : (9 * powerSum 9 4 count) % 5 = (4 * (count * 4 ^ (count - 1))) % 5 :=
        mul_mod_congr hNine ih'
      have hPow : 4 * 4 ^ (count - 1) = 4 ^ count := by
        rw [← Nat.pow_succ']
        congr 1
        omega
      have hLeft : (4 ^ count + 9 * powerSum 9 4 count) % 5 =
          (4 ^ count + 4 * (count * 4 ^ (count - 1))) % 5 := by
        have hL := Nat.add_mod (4 ^ count) (9 * powerSum 9 4 count) 5
        have hR := Nat.add_mod (4 ^ count) (4 * (count * 4 ^ (count - 1))) 5
        rw [hL, hR, hMul]
      rw [hLeft]
      have hEq : 4 * (count * 4 ^ (count - 1)) = count * 4 ^ count := by
        rw [← hPow]
        ac_rfl
      rw [hEq]
      have : 4 ^ count + count * 4 ^ count = (count + 1) * 4 ^ count := by
        rw [Nat.add_mul]
        simp [Nat.add_comm]
      rw [this]

theorem four_pow_not_div_five (exponent : Nat) : 4 ^ exponent % 5 ≠ 0 := by
  induction exponent with
  | zero => decide
  | succ exponent ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    omega

theorem geometric_difference (base other count : Nat) (hLe : other ≤ base) :
    base ^ count - other ^ count = (base - other) * powerSum base other count := by
  induction count with
  | zero => simp [powerSum]
  | succ count ih =>
    have hPowB : base ^ (count + 1) = base * base ^ count := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have hPowO : other ^ (count + 1) = other * other ^ count := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have hOtherPow : other ^ count ≤ base ^ count := Nat.pow_le_pow_left hLe _
    have hSplit : base * base ^ count - other * other ^ count =
        base * (base ^ count - other ^ count) + (base - other) * other ^ count := by
      have h1 : base * base ^ count = base * (base ^ count - other ^ count) + base * other ^ count := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hOtherPow]
      have h2 : other * other ^ count ≤ base * other ^ count := Nat.mul_le_mul_right _ hLe
      have h3 : base * other ^ count - other * other ^ count = (base - other) * other ^ count := by
        rw [Nat.sub_mul]
      omega
    rw [hPowB, hPowO, hSplit, ih]
    change base * ((base - other) * powerSum base other count) + (base - other) * other ^ count =
      (base - other) * (other ^ count + base * powerSum base other count)
    rw [Nat.mul_add]
    ac_rfl

theorem nine_pow_sub_four_pow_div_five {count : Nat} (_hCount : count ≥ 1) :
    5 ∣ 9 ^ count - 4 ^ count := by
  have hDiff := geometric_difference 9 4 count (by decide)
  rw [hDiff]
  exact Nat.dvd_mul_right 5 _

theorem nine_pow_sub_four_pow_not_div_twentyfive
    {count : Nat} (hCount : count ≥ 1) (hNot : count % 5 ≠ 0) :
    ¬ 25 ∣ 9 ^ count - 4 ^ count := by
  intro hDvd
  have hDiff := geometric_difference 9 4 count (by decide)
  rw [hDiff] at hDvd
  -- 25 ∣ 5 * powerSum ⇒ 5 ∣ powerSum
  have hFive : 5 ∣ powerSum 9 4 count := by
    obtain ⟨k, hk⟩ := hDvd
    refine ⟨k, ?_⟩
    have : 5 * powerSum 9 4 count = 5 * (5 * k) := by
      omega
    exact Nat.eq_of_mul_eq_mul_left (by decide) this
  have hMod := powerSum_nine_four_mod_five count hCount
  have hZero : powerSum 9 4 count % 5 = 0 := Nat.mod_eq_zero_of_dvd hFive
  have hProd : (count * 4 ^ (count - 1)) % 5 = 0 := by
    rw [← hMod]
    exact hZero
  have hDiv : 5 ∣ count * 4 ^ (count - 1) := Nat.dvd_of_mod_eq_zero hProd
  have hCop : Nat.Coprime 5 (4 ^ (count - 1)) := by
    -- 5 prime and doesn't divide 4
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.gcd_eq_one_iff.mpr
    intro c hc5 hc4
    have hcLe : c ≤ 5 := Nat.le_of_dvd (by decide) hc5
    have hcPos : c ≥ 1 := Nat.pos_of_dvd_of_pos hc5 (by decide)
    by_cases h1 : c = 1
    · exact h1
    · have hDiv4 : c ∣ 4 ^ (count - 1) := hc4
      -- c is 5 or ... if c divides 5 and c>1, c=5
      have : c = 5 := by
        have hCases : c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by omega
        rcases hCases with h | h | h | h
        · subst h
          have : 5 % 2 = 0 := Nat.mod_eq_zero_of_dvd hc5
          omega
        · subst h
          have : 5 % 3 = 0 := Nat.mod_eq_zero_of_dvd hc5
          omega
        · subst h
          have : 5 % 4 = 0 := Nat.mod_eq_zero_of_dvd hc5
          omega
        · exact h
      subst this
      have := four_pow_not_div_five (count - 1)
      have : 4 ^ (count - 1) % 5 = 0 := Nat.mod_eq_zero_of_dvd hDiv4
      omega
  have hCountDiv : 5 ∣ count := Nat.Coprime.dvd_of_dvd_mul_right hCop hDiv
  have : count % 5 = 0 := Nat.mod_eq_zero_of_dvd hCountDiv
  omega



theorem powerSum_five (base other : Nat) :
    powerSum base other 5 =
      other ^ 4 + base * other ^ 3 + base ^ 2 * other ^ 2 + base ^ 3 * other + base ^ 4 := by
  simp [powerSum, Nat.mul_add, Nat.pow_succ, Nat.mul_comm, Nat.mul_left_comm]
  ac_rfl

theorem fifth_power_difference (base other : Nat) (hLe : other ≤ base) :
    base ^ 5 - other ^ 5 =
      (base - other) * (other ^ 4 + base * other ^ 3 + base ^ 2 * other ^ 2 + base ^ 3 * other + base ^ 4) := by
  have := geometric_difference base other 5 hLe
  rw [this, powerSum_five]



def greenTwoRedSevenGreenSix : LimbWord :=
  List.replicate 2 SegmentStep.longStep ++
    List.replicate 7 SegmentStep.shortStep ++
    List.replicate 6 SegmentStep.longStep

theorem greenTwo_redSeven_greenSix_balance :
    balanceNumerator greenTwoRedSevenGreenSix = 569033705 ∧
    outgrowingSlope greenTwoRedSevenGreenSix = 19205525 := by
  decide

theorem greenTwo_redSeven_greenSix_reduced :
    569033705 = 5 * 113806741 ∧
    19205525 = 5 * 3841105 ∧
    Nat.gcd 113806741 3841105 = 1 := by
  decide

theorem greenTwo_redSeven_greenSix_gaps :
    16471920 % 5 = 0 ∧ 16471920 % 25 = 20 ∧
    35677445 % 5 = 0 ∧ 35677445 % 25 = 20 ∧
    54882970 % 5 = 0 ∧ 54882970 % 25 = 20 ∧
    35677445 = 16471920 + 19205525 ∧
    54882970 = 35677445 + 19205525 ∧
    19205525 % 25 = 0 ∧ 19205525 % 125 = 25 := by
  decide

theorem powers_of_five_ladder_starts :
    (2 ^ (18 + 1) - 3 ^ (8 + 1)) % 5 = 0 ∧
    (2 ^ (18 + 7) - 3 ^ (8 + 7)) % 25 = 0 ∧
    (2 ^ (18 + 27) - 3 ^ (8 + 27)) % 125 = 0 ∧
    (2 ^ (18 + 77) - 3 ^ (8 + 77)) % 625 = 0 := by
  decide


end LeanStructural
