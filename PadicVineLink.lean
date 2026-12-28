import FilterLadderResidueGrowth

/-!
# p-Adic Valuation Link to the Filter Ladder

Pure `Nat` formalization connecting the 3-adic valuation row (`threeAdicVal`) to:
1. Layer 1, Layer 3, and Layer 4 vine deaths and segment lengths in `FilterLadderResidueGrowth`.
2. Exact 3-adic draining for the two single-cycle step maps:
   - `oneGreenCycleStep node = (8 * node - 5) / 9` (`G₁ + R₁`), which both strictly shrinks
     and drains `threeAdicVal (node + 5)` by 2 per cycle.
   - `twoGreenCycleStep node = (32 * node - 23) / 27` (`G₂ + R₁`), which strictly grows
     yet drains `threeAdicVal (5 * node - 23)` by 3 per cycle, forcing `27 ^ k ∣ 5 * node - 23`.
3. Concrete `wordFilterTower (word : Nat → Bool) : FilterTower` for every infinite word of
   `G₁` (`false`) and `G₂` (`true`) cycles, proving every finite prefix has infinitely many
   positive-integer solutions and bridging directly to `filterTower_finite_nonempty_infinite_empty`.
4. Exact 5-adic orthogonality: every Layer 4 continuing branch and vine branch hits every
   residue modulo 5 infinitely often, showing the 5-adic row imposes no constraint on the
   `{R₁, G₁, G₂}` filter ladder.

Zero `sorry`, zero `native_decide`, no Mathlib, standard axioms only.
-/

namespace LeanStructural

/-! ## Part 1: Explicit 3-adic valuation bridge for Layers 1, 3, and 4 -/

/-- Any positive multiple of 3 has positive 3-adic valuation. -/
theorem threeAdicVal_pos_of_three_dvd {node : Nat} (hPos : 0 < node) (hDvd : node % 3 = 0) :
    0 < threeAdicVal node := by
  have hEq : node = 3 * (node / 3) := by omega
  have hQuotPos : 0 < node / 3 := by omega
  rw [hEq, threeAdicVal_three_mul hQuotPos]
  omega

/-- Layer 1 red vine family `3 + 24 * index` has positive 3-adic valuation. -/
theorem layerOne_three_mod_twentyFour_threeAdicVal_pos (index : Nat) :
    0 < threeAdicVal (3 + 24 * index) := by
  apply threeAdicVal_pos_of_three_dvd <;> omega

/-- Every interior Layer 2 node `43 + 48 * index` satisfies `threeAdicVal (node - 1) ≥ 1`. -/
theorem layerTwo_interior_threeAdicVal_pos (index : Nat) :
    0 < threeAdicVal (43 + 48 * index - 1) := by
  apply threeAdicVal_pos_of_three_dvd <;> omega

/-- Layer 3 one-green-step continuing family `139 + 144 * index` has exact `threeAdicVal (node - 1) = 1`. -/
theorem layerThree_oneGreenStep_threeAdicVal (index : Nat) :
    threeAdicVal (139 + 144 * index - 1) = 1 := by
  have hEq : 139 + 144 * index - 1 = 3 * (46 + 48 * index) := by omega
  rw [hEq, threeAdicVal_three_mul (by omega)]
  have hNot : (46 + 48 * index) % 3 ≠ 0 := by omega
  rw [threeAdicVal_not_dvd hNot]

/-- Layer 3 two-green-step continuing family `91 + 432 * index` has exact `threeAdicVal (node - 1) = 2`. -/
theorem layerThree_twoGreenSteps_threeAdicVal (index : Nat) :
    threeAdicVal (91 + 432 * index - 1) = 2 := by
  have hEq : 91 + 432 * index - 1 = 3 ^ 2 * (10 + 48 * index) := by omega
  rw [hEq, threeAdicVal_pow_three_mul 2 (by omega)]
  have hNot : (10 + 48 * index) % 3 ≠ 0 := by omega
  rw [threeAdicVal_not_dvd hNot]

/-- Layer 4 `G₁` red-vine lift (`139 + 144 * (3 * index)`) lands on a node with positive 3-adic valuation. -/
theorem layerFour_oneGreenStep_redVine_threeAdicVal_pos (index : Nat) :
    0 < threeAdicVal ((8 * (139 + 144 * (3 * index)) - 5) / 9) := by
  have hEq : (8 * (139 + 144 * (3 * index)) - 5) / 9 = 123 + 384 * index := by omega
  rw [hEq]
  apply threeAdicVal_pos_of_three_dvd <;> omega

/-- Layer 4 `G₂` red-vine lift (`91 + 432 * (2 + 3 * index)`) lands on a node with positive 3-adic valuation. -/
theorem layerFour_twoGreenSteps_redVine_threeAdicVal_pos (index : Nat) :
    0 < threeAdicVal ((32 * (91 + 432 * (2 + 3 * index)) - 23) / 27) := by
  have hEq : (32 * (91 + 432 * (2 + 3 * index)) - 23) / 27 = 1131 + 1536 * index := by omega
  rw [hEq]
  apply threeAdicVal_pos_of_three_dvd <;> omega

/-- Single-joint green vine test in 3-adic terms: draining `greenSteps = threeAdicVal (node - 1)`
    factors of 3 from `node - 1 = 2 * 3 ^ greenSteps * coprimeFactor` forces the green endpoint
    `2 ^ (2 * greenSteps + 1) * coprimeFactor + 1` to have positive 3-adic valuation when
    `coprimeFactor % 3 = 1`, and zero 3-adic valuation when `coprimeFactor % 3 = 2`. -/
theorem pow_four_mul_two_mod_three (steps : Nat) : 2 ^ (2 * steps + 1) % 3 = 2 := by
  induction steps with
  | zero => decide
  | succ steps ih =>
    have hEq : 2 ^ (2 * (steps + 1) + 1) = 4 * 2 ^ (2 * steps + 1) := by
      rw [show 2 * (steps + 1) + 1 = 2 * steps + 1 + 2 by omega, Nat.pow_add]
      omega
    rw [hEq]
    omega

theorem greenEndpoint_threeAdicVal_pos_of_coprime_mod_one (steps coprimeFactor : Nat)
    (hMod : coprimeFactor % 3 = 1) :
    0 < threeAdicVal (2 ^ (2 * steps + 1) * coprimeFactor + 1) := by
  have hPow := pow_four_mul_two_mod_three steps
  have hDvd : (2 ^ (2 * steps + 1) * coprimeFactor + 1) % 3 = 0 := by
    have hMul : (2 ^ (2 * steps + 1) * coprimeFactor) % 3 = 2 := by
      rw [Nat.mul_mod, hPow, hMod]
    omega
  exact threeAdicVal_pos_of_three_dvd (by omega) hDvd

theorem greenEndpoint_threeAdicVal_zero_of_coprime_mod_two (steps coprimeFactor : Nat)
    (hMod : coprimeFactor % 3 = 2) :
    threeAdicVal (2 ^ (2 * steps + 1) * coprimeFactor + 1) = 0 := by
  have hPow := pow_four_mul_two_mod_three steps
  have hNot : (2 ^ (2 * steps + 1) * coprimeFactor + 1) % 3 ≠ 0 := by
    have hMul : (2 ^ (2 * steps + 1) * coprimeFactor) % 3 = 1 := by
      rw [Nat.mul_mod, hPow, hMod]
    omega
  exact threeAdicVal_not_dvd hNot

/-! ## Part 2: Exact 3-adic draining for All-`G₁` and All-`G₂` cycle chains -/

/-- One `G₁ + R₁` cycle map on the interior red family `427 + 432 * index`. -/
def oneGreenCycleStep (node : Nat) : Nat := (8 * node - 5) / 9

/-- One `G₂ + R₁` cycle map on the interior red family `523 + 1296 * index`. -/
def twoGreenCycleStep (node : Nat) : Nat := (32 * node - 23) / 27

/-- On `node % 432 = 427`, `oneGreenCycleStep` is exact and strictly shrinks `node`. -/
theorem oneGreenCycleStep_exact_and_lt {node : Nat} (hMod : node % 432 = 427) :
    9 * oneGreenCycleStep node = 8 * node - 5 ∧
    oneGreenCycleStep node < node ∧
    oneGreenCycleStep node % 48 = 43 := by
  unfold oneGreenCycleStep
  omega

/-- Linear form identity for `G₁ + R₁`: `9 * (nextRed + 5) = 8 * (red + 5)`. -/
theorem oneGreenCycleStep_add_five {node : Nat} (hMod : node % 432 = 427) :
    9 * (oneGreenCycleStep node + 5) = 8 * (node + 5) := by
  have ⟨hExact, _, _⟩ := oneGreenCycleStep_exact_and_lt hMod
  omega

/-- Every `G₁ + R₁` cycle drains `threeAdicVal (node + 5)` by exactly 2. -/
theorem oneGreenCycleStep_threeAdicVal_drains {node : Nat} (hMod : node % 432 = 427) :
    threeAdicVal (node + 5) = threeAdicVal (oneGreenCycleStep node + 5) + 2 := by
  have hLin := oneGreenCycleStep_add_five hMod
  have hNextPos : 0 < oneGreenCycleStep node + 5 := by omega
  have hValEq : threeAdicVal (9 * (oneGreenCycleStep node + 5)) = threeAdicVal (8 * (node + 5)) :=
    congrArg threeAdicVal hLin
  have hLeft : threeAdicVal (9 * (oneGreenCycleStep node + 5)) =
      2 + threeAdicVal (oneGreenCycleStep node + 5) := by
    rw [show 9 * (oneGreenCycleStep node + 5) = 3 ^ 2 * (oneGreenCycleStep node + 5) by omega]
    exact threeAdicVal_pow_three_mul 2 hNextPos
  have hRight : threeAdicVal (8 * (node + 5)) = threeAdicVal (node + 5) :=
    threeAdicVal_coprime_mul (by decide) (node + 5)
  omega

/-- No infinite chain of `G₁ + R₁` cycles can stay in `427 mod 432`. -/
theorem no_infinite_all_oneGreenCycle_chain :
    ¬ ∃ chain : Nat → Nat, ∀ step,
      chain step % 432 = 427 ∧ chain (step + 1) = oneGreenCycleStep (chain step) := by
  rintro ⟨chain, hChain⟩
  have hDrop : ∀ step, chain step + step ≤ chain 0 := by
    intro step
    induction step with
    | zero => omega
    | succ step ih =>
      have ⟨hMod, hNext⟩ := hChain step
      have ⟨_, hLt, _⟩ := oneGreenCycleStep_exact_and_lt hMod
      omega
  have hContra := hDrop (chain 0 + 1)
  omega

/-- No eventually-all-`G₁` tail can stay in `427 mod 432`. -/
theorem no_eventual_all_oneGreenCycle_tail (startStep : Nat) :
    ¬ ∃ chain : Nat → Nat, ∀ step, startStep ≤ step →
      chain step % 432 = 427 ∧ chain (step + 1) = oneGreenCycleStep (chain step) := by
  rintro ⟨chain, hChain⟩
  apply no_infinite_all_oneGreenCycle_chain
  refine ⟨fun step => chain (startStep + step), ?_⟩
  intro step
  have h := hChain (startStep + step) (by omega)
  simpa [Nat.add_assoc] using h

/-- On `node % 1296 = 523`, `twoGreenCycleStep` is exact and strictly GROWS `node`. -/
theorem twoGreenCycleStep_exact_and_gt {node : Nat} (hMod : node % 1296 = 523) :
    27 * twoGreenCycleStep node = 32 * node - 23 ∧
    node < twoGreenCycleStep node ∧
    twoGreenCycleStep node % 48 = 43 := by
  unfold twoGreenCycleStep
  omega

/-- Linear form identity for `G₂ + R₁`: `27 * (5 * nextRed - 23) = 32 * (5 * red - 23)`. -/
theorem twoGreenCycleStep_five_mul_sub_twentyThree {node : Nat} (hMod : node % 1296 = 523) :
    27 * (5 * twoGreenCycleStep node - 23) = 32 * (5 * node - 23) := by
  have ⟨hExact, _, _⟩ := twoGreenCycleStep_exact_and_gt hMod
  omega

/-- Every `G₂ + R₁` cycle drains `threeAdicVal (5 * node - 23)` by exactly 3, even though
    `node` itself strictly increases. -/
theorem twoGreenCycleStep_threeAdicVal_drains {node : Nat} (hMod : node % 1296 = 523) :
    threeAdicVal (5 * node - 23) = threeAdicVal (5 * twoGreenCycleStep node - 23) + 3 := by
  have hLin := twoGreenCycleStep_five_mul_sub_twentyThree hMod
  have ⟨_, hGt, _⟩ := twoGreenCycleStep_exact_and_gt hMod
  have hNextPos : 0 < 5 * twoGreenCycleStep node - 23 := by omega
  have hValEq : threeAdicVal (27 * (5 * twoGreenCycleStep node - 23)) =
      threeAdicVal (32 * (5 * node - 23)) :=
    congrArg threeAdicVal hLin
  have hLeft : threeAdicVal (27 * (5 * twoGreenCycleStep node - 23)) =
      3 + threeAdicVal (5 * twoGreenCycleStep node - 23) := by
    rw [show 27 * (5 * twoGreenCycleStep node - 23) = 3 ^ 3 * (5 * twoGreenCycleStep node - 23) by omega]
    exact threeAdicVal_pow_three_mul 3 hNextPos
  have hRight : threeAdicVal (32 * (5 * node - 23)) = threeAdicVal (5 * node - 23) :=
    threeAdicVal_coprime_mul (by decide) (5 * node - 23)
  omega

/-- After `steps` consecutive `G₂ + R₁` cycles, `threeAdicVal (5 * chain 0 - 23)` is at least `3 * steps`. -/
theorem twoGreenCycle_chain_threeAdicVal_bound {chain : Nat → Nat} {steps : Nat}
    (hChain : ∀ step, step < steps →
      chain step % 1296 = 523 ∧ chain (step + 1) = twoGreenCycleStep (chain step)) :
    threeAdicVal (5 * chain 0 - 23) = threeAdicVal (5 * chain steps - 23) + 3 * steps := by
  induction steps with
  | zero => omega
  | succ steps ih =>
    have hPrev := ih (fun step hLt => hChain step (by omega))
    have ⟨hMod, hNext⟩ := hChain steps (by omega)
    have hDrain := twoGreenCycleStep_threeAdicVal_drains hMod
    rw [← hNext] at hDrain
    omega

/-- No infinite chain of `G₂ + R₁` cycles can stay in `523 mod 1296`, proved purely by
    3-adic draining of `5 * chain 0 - 23`. -/
theorem no_infinite_all_twoGreenCycle_chain :
    ¬ ∃ chain : Nat → Nat, ∀ step,
      chain step % 1296 = 523 ∧ chain (step + 1) = twoGreenCycleStep (chain step) := by
  rintro ⟨chain, hChain⟩
  have hBound := twoGreenCycle_chain_threeAdicVal_bound (chain := chain)
    (steps := threeAdicVal (5 * chain 0 - 23) + 1) (fun step _ => hChain step)
  omega

/-- No eventually-all-`G₂` tail can stay in `523 mod 1296`. -/
theorem no_eventual_all_twoGreenCycle_tail (startStep : Nat) :
    ¬ ∃ chain : Nat → Nat, ∀ step, startStep ≤ step →
      chain step % 1296 = 523 ∧ chain (step + 1) = twoGreenCycleStep (chain step) := by
  rintro ⟨chain, hChain⟩
  apply no_infinite_all_twoGreenCycle_chain
  refine ⟨fun step => chain (startStep + step), ?_⟩
  intro step
  have h := hChain (startStep + step) (by omega)
  simpa [Nat.add_assoc] using h

/-! ## Part 3: Concrete `wordFilterTower` for any infinite word in `{G₁, G₂}^∞` -/

/-- Multiplicative inverse modulo 9 for any number not divisible by 3 (via `a^5 mod 9`). -/
def invModNine (a : Nat) : Nat := (a % 9) ^ 5 % 9

theorem invModNine_spec {a : Nat} (hCoprime : a % 3 ≠ 0) : (a * invModNine a) % 9 = 1 := by
  unfold invModNine
  rw [Nat.mul_mod, Nat.mod_mod]
  have hCases : a % 9 = 1 ∨ a % 9 = 2 ∨ a % 9 = 4 ∨ a % 9 = 5 ∨ a % 9 = 7 ∨ a % 9 = 8 := by omega
  rcases hCases with h | h | h | h | h | h <;> simp [h]

/-- Multiplicative inverse modulo 27 for any number not divisible by 3 (explicit table on `a % 27`). -/
def invModTwentySeven (a : Nat) : Nat :=
  match a % 27 with
  | 1 => 1   | 2 => 14  | 4 => 7   | 5 => 11  | 7 => 4   | 8 => 17
  | 10 => 19 | 11 => 5  | 13 => 25 | 14 => 2  | 16 => 22 | 17 => 8
  | 19 => 10 | 20 => 23 | 22 => 16 | 23 => 20 | 25 => 13 | 26 => 26
  | _ => 0

theorem invModTwentySeven_spec {a : Nat} (hCoprime : a % 3 ≠ 0) :
    (a * invModTwentySeven a) % 27 = 1 := by
  unfold invModTwentySeven
  rw [Nat.mul_mod]
  have hCases :
      a % 27 = 1 ∨ a % 27 = 2 ∨ a % 27 = 4 ∨ a % 27 = 5 ∨ a % 27 = 7 ∨ a % 27 = 8 ∨
      a % 27 = 10 ∨ a % 27 = 11 ∨ a % 27 = 13 ∨ a % 27 = 14 ∨ a % 27 = 16 ∨ a % 27 = 17 ∨
      a % 27 = 19 ∨ a % 27 = 20 ∨ a % 27 = 22 ∨ a % 27 = 23 ∨ a % 27 = 25 ∨ a % 27 = 26 := by
    omega
  rcases hCases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp [h]

/-- State carried at each layer of `wordFilterTower`. -/
structure WordTowerState where
  modulus : Nat
  residue : Nat
  powerOfTwo : Nat
  image : Nat

/-- Step modulus for one cycle: 9 for `G₁` (`false`), 27 for `G₂` (`true`). -/
def cycleStepMod (isTwoGreen : Bool) : Nat := if isTwoGreen then 27 else 9

/-- Target quotient `(y - 43) / 48` modulo `cycleStepMod`: 8 for `G₁`, 10 for `G₂`. -/
def cycleTargetQuot (isTwoGreen : Bool) : Nat := if isTwoGreen then 10 else 8

/-- Unique lift digit `j < cycleStepMod` advancing `state` by one `G₁` or `G₂` cycle. -/
def cycleLiftDigit (isTwoGreen : Bool) (state : WordTowerState) : Nat :=
  let stepMod := cycleStepMod isTwoGreen
  let targetQ := cycleTargetQuot isTwoGreen
  let curQ := (state.image - 43) / 48
  let diff := (targetQ + stepMod - curQ % stepMod) % stepMod
  let invA := if isTwoGreen then invModTwentySeven state.powerOfTwo else invModNine state.powerOfTwo
  (diff * invA) % stepMod

theorem cycleLiftDigit_lt (isTwoGreen : Bool) (state : WordTowerState) :
    cycleLiftDigit isTwoGreen state < cycleStepMod isTwoGreen := by
  unfold cycleLiftDigit cycleStepMod
  cases isTwoGreen <;> exact Nat.mod_lt _ (by decide)

/-- Advance `WordTowerState` by one `G₁` or `G₂` cycle. -/
def wordTowerStep (isTwoGreen : Bool) (state : WordTowerState) : WordTowerState :=
  let lift := cycleLiftDigit isTwoGreen state
  let liftedImage := state.image + 48 * state.powerOfTwo * lift
  { modulus := state.modulus * cycleStepMod isTwoGreen
    residue := state.residue + state.modulus * lift
    powerOfTwo := state.powerOfTwo * (if isTwoGreen then 32 else 8)
    image := if isTwoGreen then twoGreenCycleStep liftedImage else oneGreenCycleStep liftedImage }

/-- Layer-`layer` state of the filter tower for an infinite word `word : Nat → Bool`
    (`false = G₁`, `true = G₂`). -/
def wordTowerState (word : Nat → Bool) : Nat → WordTowerState
  | 0 => { modulus := 48, residue := 43, powerOfTwo := 1, image := 43 }
  | layer + 1 => wordTowerStep (word layer) (wordTowerState word layer)

/-- One step of `wordTowerStep` preserves all four tower invariants. -/
theorem wordTowerStep_invariants (b : Bool) (st : WordTowerState)
    (hModPos : 0 < st.modulus) (hResLt : st.residue < st.modulus)
    (hCoprime : st.powerOfTwo % 3 ≠ 0) (hImgMod : st.image % 48 = 43) :
    0 < (wordTowerStep b st).modulus ∧
    (wordTowerStep b st).residue < (wordTowerStep b st).modulus ∧
    (wordTowerStep b st).powerOfTwo % 3 ≠ 0 ∧
    (wordTowerStep b st).image % 48 = 43 := by
  dsimp only [wordTowerStep]
  have hLiftLt : cycleLiftDigit b st < cycleStepMod b := cycleLiftDigit_lt b st
  have hStepPos : 0 < cycleStepMod b := by cases b <;> decide
  have hNextModPos : 0 < st.modulus * cycleStepMod b := Nat.mul_pos hModPos hStepPos
  have hNextResLt : st.residue + st.modulus * cycleLiftDigit b st < st.modulus * cycleStepMod b := by
    have h1 : st.modulus * cycleLiftDigit b st + st.modulus ≤ st.modulus * cycleStepMod b := by
      rw [← Nat.mul_add_one]
      exact Nat.mul_le_mul_left st.modulus hLiftLt
    omega
  have hNextCoprime : (st.powerOfTwo * (if b then 32 else 8)) % 3 ≠ 0 := by
    cases b <;> simp <;> omega
  have hNextImgMod :
      (if b then twoGreenCycleStep (st.image + 48 * st.powerOfTwo * cycleLiftDigit b st)
       else oneGreenCycleStep (st.image + 48 * st.powerOfTwo * cycleLiftDigit b st)) % 48 = 43 := by
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hLiftDef : cycleLiftDigit false st =
          (((8 + 9 - ((st.image - 43) / 48) % 9) % 9) * invModNine st.powerOfTwo) % 9 := rfl
      have hInv : (st.powerOfTwo * invModNine st.powerOfTwo) % 9 = 1 := invModNine_spec hCoprime
      have hCong : ((st.image - 43) / 48 + st.powerOfTwo * cycleLiftDigit false st) % 9 = 8 := by
        rw [hLiftDef]
        have hProd : (st.powerOfTwo * ((((8 + 9 - (st.image - 43) / 48 % 9) % 9) * invModNine st.powerOfTwo) % 9)) % 9 =
            (8 + 9 - (st.image - 43) / 48 % 9) % 9 := by
          calc (st.powerOfTwo * ((((8 + 9 - (st.image - 43) / 48 % 9) % 9) * invModNine st.powerOfTwo) % 9)) % 9
              = (st.powerOfTwo * (((8 + 9 - (st.image - 43) / 48 % 9) % 9) * invModNine st.powerOfTwo)) % 9 := by
                rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
            _ = (((8 + 9 - (st.image - 43) / 48 % 9) % 9) * (st.powerOfTwo * invModNine st.powerOfTwo)) % 9 := by
                rw [Nat.mul_left_comm]
            _ = (((8 + 9 - (st.image - 43) / 48 % 9) % 9) * ((st.powerOfTwo * invModNine st.powerOfTwo) % 9)) % 9 := by
                rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
            _ = (((8 + 9 - (st.image - 43) / 48 % 9) % 9) * 1) % 9 := by rw [hInv]
            _ = ((8 + 9 - (st.image - 43) / 48 % 9) % 9) % 9 := by simp
            _ = (8 + 9 - (st.image - 43) / 48 % 9) % 9 := Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
        rw [Nat.add_mod, hProd]
        omega
      have hLiftedMod : (st.image + 48 * st.powerOfTwo * cycleLiftDigit false st) % 432 = 427 := by
        have hDecomp : st.image = 43 + 48 * ((st.image - 43) / 48) := by omega
        have hEq : st.image + 48 * st.powerOfTwo * cycleLiftDigit false st =
            43 + 48 * ((st.image - 43) / 48 + st.powerOfTwo * cycleLiftDigit false st) := by
          rw [hDecomp, Nat.mul_add, ← Nat.mul_assoc]; omega
        rw [hEq]
        omega
      exact (oneGreenCycleStep_exact_and_lt hLiftedMod).2.2
    | true =>
      simp only [↓reduceIte]
      have hLiftDef : cycleLiftDigit true st =
          (((10 + 27 - ((st.image - 43) / 48) % 27) % 27) * invModTwentySeven st.powerOfTwo) % 27 := rfl
      have hInv : (st.powerOfTwo * invModTwentySeven st.powerOfTwo) % 27 = 1 := invModTwentySeven_spec hCoprime
      have hCong : ((st.image - 43) / 48 + st.powerOfTwo * cycleLiftDigit true st) % 27 = 10 := by
        rw [hLiftDef]
        have hProd : (st.powerOfTwo * ((((10 + 27 - (st.image - 43) / 48 % 27) % 27) * invModTwentySeven st.powerOfTwo) % 27)) % 27 =
            (10 + 27 - (st.image - 43) / 48 % 27) % 27 := by
          calc (st.powerOfTwo * ((((10 + 27 - (st.image - 43) / 48 % 27) % 27) * invModTwentySeven st.powerOfTwo) % 27)) % 27
              = (st.powerOfTwo * (((10 + 27 - (st.image - 43) / 48 % 27) % 27) * invModTwentySeven st.powerOfTwo)) % 27 := by
                rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
            _ = (((10 + 27 - (st.image - 43) / 48 % 27) % 27) * (st.powerOfTwo * invModTwentySeven st.powerOfTwo)) % 27 := by
                rw [Nat.mul_left_comm]
            _ = (((10 + 27 - (st.image - 43) / 48 % 27) % 27) * ((st.powerOfTwo * invModTwentySeven st.powerOfTwo) % 27)) % 27 := by
                rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
            _ = (((10 + 27 - (st.image - 43) / 48 % 27) % 27) * 1) % 27 := by rw [hInv]
            _ = ((10 + 27 - (st.image - 43) / 48 % 27) % 27) % 27 := by simp
            _ = (10 + 27 - (st.image - 43) / 48 % 27) % 27 := Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
        rw [Nat.add_mod, hProd]
        omega
      have hLiftedMod : (st.image + 48 * st.powerOfTwo * cycleLiftDigit true st) % 1296 = 523 := by
        have hDecomp : st.image = 43 + 48 * ((st.image - 43) / 48) := by omega
        have hEq : st.image + 48 * st.powerOfTwo * cycleLiftDigit true st =
            43 + 48 * ((st.image - 43) / 48 + st.powerOfTwo * cycleLiftDigit true st) := by
          rw [hDecomp, Nat.mul_add, ← Nat.mul_assoc]; omega
        rw [hEq]
        omega
      exact (twoGreenCycleStep_exact_and_gt hLiftedMod).2.2
  exact ⟨hNextModPos, hNextResLt, hNextCoprime, hNextImgMod⟩

/-- Every `WordTowerState` maintains positivity of modulus, `residue < modulus`,
    `powerOfTwo % 3 ≠ 0`, and `image % 48 = 43`. -/
theorem wordTowerState_invariants (word : Nat → Bool) (layer : Nat) :
    0 < (wordTowerState word layer).modulus ∧
    (wordTowerState word layer).residue < (wordTowerState word layer).modulus ∧
    (wordTowerState word layer).powerOfTwo % 3 ≠ 0 ∧
    (wordTowerState word layer).image % 48 = 43 := by
  induction layer with
  | zero => simp [wordTowerState]
  | succ layer ih =>
    rcases ih with ⟨h1, h2, h3, h4⟩
    exact wordTowerStep_invariants (word layer) (wordTowerState word layer) h1 h2 h3 h4

/-- The concrete `FilterTower` for any infinite word `word : Nat → Bool` in `{G₁, G₂}^∞`. -/
def wordFilterTower (word : Nat → Bool) : FilterTower where
  modulus := fun layer => (wordTowerState word layer).modulus
  residue := fun layer => (wordTowerState word layer).residue
  modulus_pos := fun layer => (wordTowerState_invariants word layer).1
  residue_lt_modulus := fun layer => (wordTowerState_invariants word layer).2.1
  modulus_dvd_succ := fun layer => ⟨cycleStepMod (word layer), rfl⟩
  residue_compat := fun layer => by
    change ((wordTowerState word layer).residue +
      (wordTowerState word layer).modulus * cycleLiftDigit (word layer) (wordTowerState word layer)) %
      (wordTowerState word layer).modulus = (wordTowerState word layer).residue
    rw [Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (wordTowerState_invariants word layer).2.1

/-- Every finite prefix of ANY infinite word in `{G₁, G₂}^∞` has arbitrarily large positive solutions. -/
theorem wordFilterTower_finite_prefix_nonempty (word : Nat → Bool) (depth bound : Nat) :
    ∃ node, bound ≤ node ∧ 0 < node ∧
      ∀ layer, layer ≤ depth →
        node % (wordFilterTower word).modulus layer = (wordFilterTower word).residue layer :=
  FilterTower.finite_prefix_has_unbounded_positive_solutions (wordFilterTower word) depth bound

/-- For any infinite word `word : Nat → Bool`, if its lift digit is nonzero infinitely often,
    then every finite prefix is nonempty while the infinite intersection is empty in `Nat`. -/
theorem wordFilterTower_empty_of_infinitely_many_nonzero_lifts (word : Nat → Bool)
    (hNonzero : ∀ startLayer, ∃ layer, startLayer ≤ layer ∧
      cycleLiftDigit (word layer) (wordTowerState word layer) ≠ 0) :
    (∀ depth bound, ∃ node, bound ≤ node ∧ 0 < node ∧
      ∀ layer, layer ≤ depth →
        node % (wordFilterTower word).modulus layer = (wordFilterTower word).residue layer) ∧
    (¬ ∃ node, ∀ layer,
      node % (wordFilterTower word).modulus layer = (wordFilterTower word).residue layer) := by
  apply FilterTower.filterTower_finite_nonempty_infinite_empty (wordFilterTower word)
  intro startLayer
  rcases hNonzero startLayer with ⟨layer, hGe, hLift⟩
  refine ⟨layer, hGe, ?_⟩
  change (wordTowerState word layer).residue +
    (wordTowerState word layer).modulus * cycleLiftDigit (word layer) (wordTowerState word layer) ≠
    (wordTowerState word layer).residue
  have hModPos := (wordTowerState_invariants word layer).1
  have hProdPos : 0 < (wordTowerState word layer).modulus * cycleLiftDigit (word layer) (wordTowerState word layer) :=
    Nat.mul_pos hModPos (Nat.pos_of_ne_zero hLift)
  omega

/-! ## Part 4: 5-adic orthogonality to the `{R₁, G₁, G₂}` filter ladder -/

/-- The Layer 4 `G₁` continuing family `427 + 432 * index` hits every residue modulo 5
    infinitely often: the 5-adic valuation row imposes zero restriction on `G₁` transitions. -/
theorem five_adic_orthogonal_to_layerFour_oneGreen (rem bound : Nat) (hRem : rem < 5) :
    ∃ index, bound ≤ 427 + 432 * index ∧ (427 + 432 * index) % 5 = rem := by
  let shift := (3 * (rem + 5 - 2)) % 5
  refine ⟨5 * bound + shift, by omega, ?_⟩
  have hShift : (2 + 2 * shift) % 5 = rem := by
    have : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 ∨ rem = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
  omega

/-- The Layer 4 `G₂` continuing family `523 + 1296 * index` hits every residue modulo 5
    infinitely often: the 5-adic valuation row imposes zero restriction on `G₂` transitions. -/
theorem five_adic_orthogonal_to_layerFour_twoGreen (rem bound : Nat) (hRem : rem < 5) :
    ∃ index, bound ≤ 523 + 1296 * index ∧ (523 + 1296 * index) % 5 = rem := by
  let shift := (rem + 5 - 3) % 5
  refine ⟨5 * bound + shift, by omega, ?_⟩
  have hShift : (3 + shift) % 5 = rem := by
    have : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 ∨ rem = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
  omega

/-- The Layer 1 red-vine family `3 + 24 * index` also hits every residue modulo 5 infinitely often. -/
theorem five_adic_orthogonal_to_layerOne_redVine (rem bound : Nat) (hRem : rem < 5) :
    ∃ index, bound ≤ 3 + 24 * index ∧ (3 + 24 * index) % 5 = rem := by
  let shift := (3 + 5 - rem) % 5
  refine ⟨5 * bound + shift, by omega, ?_⟩
  have hShift : (3 + 4 * shift) % 5 = rem := by
    have : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 ∨ rem = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
  omega

end LeanStructural
