import VineJointPairing

/-!
# VineJointSizeBound: from the published bounds to the size bounds of the vine-joint restriction

Pure Nat. The published input is stated for closed returns of odd terms and enters only as an
explicit hypothesis, `SimonsDeWegerClosedReturnBounds`. Everything that turns it into the size
bounds `JointBelowRowSpacing` and `EndsBelowPortionModuli` is proved here.
-/

namespace LeanStructural

set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000000
set_option maxHeartbeats 4000000

/-! ## Numerical comparisons of powers -/

theorem two_pow_hundred_gt_three_pow_sixtythree : 3 ^ 63 < 2 ^ 100 := by decide

theorem two_pow_1586_gt_three_pow_thousand : 3 ^ 1000 < 2 ^ 1586 := by decide

theorem block_first : 2 ^ 10 * (3 ^ 63) ^ 100 ≤ (2 ^ 100) ^ 100 := by decide

theorem block_second : 2 ^ 10 * (3 ^ 1000) ^ 10 ≤ (2 ^ 1586) ^ 10 := by decide

theorem six_fifths_fourth : 2 * 5 ^ 4 < 6 ^ 4 := by decide

theorem endpoint_power_comparison :
    1500 ^ 400 * 100000 ^ 5720 < 2 ^ 100000 := by decide

/-- `(s + 1)^n * (s - n) ≤ s^(n + 1)` for `n ≤ s`. -/
theorem succ_pow_mul_sub_le : ∀ (n s : Nat), n ≤ s → (s + 1) ^ n * (s - n) ≤ s ^ (n + 1) := by
  intro n
  induction n with
  | zero =>
    intro s _
    simp
  | succ n ih =>
    intro s hLe
    have hPrev := ih s (by omega)
    have hStep : (s + 1) * (s - (n + 1)) ≤ (s - n) * s := by
      have h1 : s - (n + 1) = s - n - 1 := by omega
      rw [h1]
      -- (s + 1) * (s - n - 1) = s * (s - n) - (n + 1)
      have hA : (s + 1) * (s - n - 1) + (n + 1) = s * (s - n) := by
        obtain ⟨d, hd⟩ : ∃ d, s - n = d + 1 := ⟨s - n - 1, by omega⟩
        have hd1 : s - n - 1 = d := by omega
        have hs : s = d + 1 + n := by omega
        rw [hd1, hd, hs]
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
        omega
      have := hA
      calc (s + 1) * (s - n - 1) ≤ s * (s - n) := by omega
        _ = (s - n) * s := Nat.mul_comm _ _
    calc (s + 1) ^ (n + 1) * (s - (n + 1))
        = (s + 1) ^ n * ((s + 1) * (s - (n + 1))) := by
          rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ (s + 1) ^ n * ((s - n) * s) := Nat.mul_le_mul_left _ hStep
      _ = ((s + 1) ^ n * (s - n)) * s := by rw [Nat.mul_assoc]
      _ ≤ s ^ (n + 1) * s := Nat.mul_le_mul_right _ hPrev
      _ = s ^ (n + 1 + 1) := by rw [← Nat.pow_succ]

/-- `(x + d)^n * (x - n * d) ≤ x^(n + 1)` for `n * d ≤ x`. -/
theorem add_pow_mul_sub_le : ∀ (n x d : Nat), n * d ≤ x → (x + d) ^ n * (x - n * d) ≤ x ^ (n + 1) := by
  intro n
  induction n with
  | zero =>
    intro x d _
    simp
  | succ n ih =>
    intro x d hLe
    have hnd : n * d ≤ x := by
      have : n * d ≤ (n + 1) * d := Nat.mul_le_mul_right d (by omega)
      omega
    have hPrev := ih x d hnd
    have hStep : (x + d) * (x - (n + 1) * d) ≤ (x - n * d) * x := by
      have hsplit : (n + 1) * d = n * d + d := by rw [Nat.succ_mul]
      obtain ⟨e, he⟩ : ∃ e, x - n * d = e + d := ⟨x - n * d - d, by omega⟩
      have h1 : x - (n + 1) * d = e := by omega
      have hx : x = e + d + n * d := by omega
      rw [h1, he]
      -- (x + d) * e ≤ (e + d) * x
      have hxe : x = e + d + n * d := hx
      have hleft : (x + d) * e = x * e + d * e := by rw [Nat.add_mul]
      have hright : (e + d) * x = e * x + d * x := by rw [Nat.add_mul]
      have hde : d * e ≤ d * x := Nat.mul_le_mul_left d (by omega)
      rw [hleft, hright, Nat.mul_comm x e]
      omega
    calc (x + d) ^ (n + 1) * (x - (n + 1) * d)
        = (x + d) ^ n * ((x + d) * (x - (n + 1) * d)) := by
          rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ (x + d) ^ n * ((x - n * d) * x) := Nat.mul_le_mul_left _ hStep
      _ = ((x + d) ^ n * (x - n * d)) * x := by rw [Nat.mul_assoc]
      _ ≤ x ^ (n + 1) * x := Nat.mul_le_mul_right _ hPrev
      _ = x ^ (n + 1 + 1) := by rw [← Nat.pow_succ]

/-- Blocks of `block` steps gain a factor `gain` in the ratio of powers. -/
theorem block_gain_pow (gain big small block : Nat)
    (hBlock : gain * small ^ block ≤ big ^ block) :
    ∀ q : Nat, gain ^ q * small ^ (block * q) ≤ big ^ (block * q) := by
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
    have hmul : (gain ^ q * small ^ (block * q)) * (gain * small ^ block) ≤
        big ^ (block * q) * big ^ block := Nat.mul_le_mul ih hBlock
    calc gain ^ (q + 1) * small ^ (block * (q + 1))
        = (gain ^ q * small ^ (block * q)) * (gain * small ^ block) := by
          rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one, Nat.pow_add]
          simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ big ^ (block * q) * big ^ block := hmul
      _ = big ^ (block * (q + 1)) := by
          rw [← Nat.pow_add, Nat.mul_add, Nat.mul_one]

/-- The ratio of `big^s` to `small^s` is at least `gain^(s / block)`, when `small ≤ big`. -/
theorem gain_pow_div_mul_pow_le (gain big small block s : Nat)
    (hBlockPos : 0 < block)
    (hBlock : gain * small ^ block ≤ big ^ block) (hLe : small ≤ big) :
    gain ^ (s / block) * small ^ s ≤ big ^ s := by
  obtain ⟨q, hq⟩ : ∃ q, s / block = q := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, s % block = t := ⟨_, rfl⟩
  have hDiv : block * q + t = s := by
    rw [← hq, ← ht]
    exact Nat.div_add_mod s block
  have htLt : t < block := by
    rw [← ht]
    exact Nat.mod_lt s hBlockPos
  have hGain := block_gain_pow gain big small block hBlock q
  have hRest : small ^ t ≤ big ^ t := Nat.pow_le_pow_left hLe _
  rw [hq, ← hDiv]
  calc gain ^ q * small ^ (block * q + t)
      = (gain ^ q * small ^ (block * q)) * small ^ t := by
        rw [Nat.pow_add, Nat.mul_assoc]
    _ ≤ big ^ (block * q) * big ^ t := Nat.mul_le_mul hGain hRest
    _ = big ^ (block * q + t) := by rw [← Nat.pow_add]

/-- From the checked endpoint onward, `constant * (10 * m + 99)^degree < 2^m`,
provided the endpoint holds and each step grows the left side by less than a factor 2. -/
theorem power_beats_polynomial_from (constant degree start : Nat)
    (hStart : constant * (10 * start + 99) ^ degree < 2 ^ start)
    (hStep : ∀ m, start ≤ m → 2 * (degree * 10) ≤ 10 * m + 99 ∧
      (10 * m + 99) * ((10 * m + 99) - degree * 10) ≤ 2 * ((10 * m + 99) - degree * 10) * (10 * m + 99) ∧
      10 * m + 99 ≤ 2 * ((10 * m + 99) - degree * 10)) :
    ∀ m, start ≤ m → constant * (10 * m + 99) ^ degree < 2 ^ m := by
  intro m hm
  induction m with
  | zero =>
    have : start = 0 := by omega
    subst this
    exact hStart
  | succ m ih =>
    by_cases hEq : start = m + 1
    · subst hEq
      exact hStart
    · have hm' : start ≤ m := by omega
      have hPrev := ih hm'
      obtain ⟨_, _, hRatio⟩ := hStep m hm'
      have hBound := add_pow_mul_sub_le degree (10 * m + 99) 10 (by
        have := (hStep m hm').1
        omega)
      -- (x + 10)^degree * (x - degree*10) ≤ x^(degree+1) = x^degree * x
      -- and x ≤ 2 * (x - degree*10)
      have hGrow : (10 * m + 109) ^ degree ≤ 2 * (10 * m + 99) ^ degree := by
        have hx : 10 * (m + 1) + 99 = 10 * m + 109 := by omega
        have hPos : 0 < (10 * m + 99) - degree * 10 := by omega
        have h1 : (10 * m + 109) ^ degree * ((10 * m + 99) - degree * 10) ≤
            (10 * m + 99) ^ degree * (10 * m + 99) := by
          have := hBound
          rw [Nat.pow_succ] at this
          have hx2 : 10 * m + 99 + 10 = 10 * m + 109 := by omega
          rw [hx2] at this
          exact this
        have h2 : (10 * m + 99) ^ degree * (10 * m + 99) ≤
            (10 * m + 99) ^ degree * (2 * ((10 * m + 99) - degree * 10)) :=
          Nat.mul_le_mul_left _ hRatio
        have h3 : (10 * m + 109) ^ degree * ((10 * m + 99) - degree * 10) ≤
            (2 * (10 * m + 99) ^ degree) * ((10 * m + 99) - degree * 10) := by
          calc (10 * m + 109) ^ degree * ((10 * m + 99) - degree * 10)
              ≤ (10 * m + 99) ^ degree * (2 * ((10 * m + 99) - degree * 10)) :=
                Nat.le_trans h1 h2
            _ = (2 * (10 * m + 99) ^ degree) * ((10 * m + 99) - degree * 10) := by
                simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        exact Nat.le_of_mul_le_mul_right h3 hPos
      have hx : 10 * (m + 1) + 99 = 10 * m + 109 := by omega
      rw [hx]
      calc constant * (10 * m + 109) ^ degree
          ≤ constant * (2 * (10 * m + 99) ^ degree) := Nat.mul_le_mul_left _ hGrow
        _ = 2 * (constant * (10 * m + 99) ^ degree) := by
            simp [Nat.mul_comm, Nat.mul_left_comm]
        _ < 2 * 2 ^ m := by
            exact Nat.mul_lt_mul_of_pos_left hPrev (by decide)
        _ = 2 ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- The step condition holds once `m` is large enough. -/
theorem step_condition_of_large (degree start : Nat) (hStart : 2 * (degree * 10) + 99 ≤ 10 * start) :
    ∀ m, start ≤ m → 2 * (degree * 10) ≤ 10 * m + 99 ∧
      (10 * m + 99) * ((10 * m + 99) - degree * 10) ≤ 2 * ((10 * m + 99) - degree * 10) * (10 * m + 99) ∧
      10 * m + 99 ≤ 2 * ((10 * m + 99) - degree * 10) := by
  intro m hm
  refine ⟨by omega, ?_, by omega⟩
  have hOne : 1 ≤ 2 := by decide
  calc (10 * m + 99) * ((10 * m + 99) - degree * 10)
      = 1 * ((10 * m + 99) * ((10 * m + 99) - degree * 10)) := by rw [Nat.one_mul]
    _ ≤ 2 * ((10 * m + 99) * ((10 * m + 99) - degree * 10)) := Nat.mul_le_mul_right _ hOne
    _ = 2 * ((10 * m + 99) - degree * 10) * (10 * m + 99) := by
        simp [Nat.mul_comm, Nat.mul_left_comm]

/-- **First size comparison.** For `s ≥ 100000001`,
`1500^100 * s^1430 * (3^63)^s < (2^100)^s`. -/
theorem first_size_comparison {s : Nat} (hs : 100000001 ≤ s) :
    1500 ^ 100 * s ^ 1430 * (3 ^ 63) ^ s < (2 ^ 100) ^ s := by
  have hPoly := power_beats_polynomial_from (1500 ^ 400) 5720 150000
    (by decide) (step_condition_of_large 5720 150000 (by decide))
  obtain ⟨q, hq⟩ : ∃ q, s / 100 = q := ⟨_, rfl⟩
  have hqLarge : 1000000 ≤ q := by
    rw [← hq]
    exact (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  have hM := hPoly (10 * q) (by omega)
  have hsBound : s ≤ 10 * (10 * q) + 99 := by
    have := Nat.div_add_mod s 100
    have hmod : s % 100 < 100 := Nat.mod_lt s (by decide)
    omega
  have hGain := gain_pow_div_mul_pow_le (2 ^ 10) (2 ^ 100) (3 ^ 63) 100 s (by decide)
    block_first (by decide)
  -- fourth powers
  have hPow : (1500 ^ 100 * s ^ 1430 * (3 ^ 63) ^ s) ^ 4 < ((2 ^ 100) ^ s) ^ 4 := by
    have hLeft : (1500 ^ 100 * s ^ 1430 * (3 ^ 63) ^ s) ^ 4 =
        1500 ^ 400 * s ^ 5720 * ((3 ^ 63) ^ s) ^ 4 := by
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
    rw [hLeft]
    have hSmall : s ^ 5720 ≤ (10 * (10 * q) + 99) ^ 5720 := Nat.pow_le_pow_left hsBound _
    have hChain : 1500 ^ 400 * s ^ 5720 * ((3 ^ 63) ^ s) ^ 4 < ((2 ^ 100) ^ s) ^ 4 := by
      have hA : 1500 ^ 400 * s ^ 5720 < 2 ^ (10 * q) := by
        calc 1500 ^ 400 * s ^ 5720 ≤ 1500 ^ 400 * (10 * (10 * q) + 99) ^ 5720 :=
              Nat.mul_le_mul_left _ hSmall
          _ < 2 ^ (10 * q) := hM
      -- ((3^63)^s)^4 = (3^63)^(4s)
      have hB : ((3 ^ 63) ^ s) ^ 4 = (3 ^ 63) ^ (s * 4) := by rw [← Nat.pow_mul]
      have hC : ((2 ^ 100) ^ s) ^ 4 = (2 ^ 100) ^ (s * 4) := by rw [← Nat.pow_mul]
      have hGain4 := gain_pow_div_mul_pow_le (2 ^ 10) (2 ^ 100) (3 ^ 63) 100 (s * 4) (by decide)
        block_first (by decide)
      have hDiv : 10 * q ≤ 10 * ((s * 4) / 100) := by
        have h1 : q ≤ s / 100 := by omega
        have h2 : s / 100 ≤ (s * 4) / 100 := Nat.div_le_div_right (by omega)
        omega
      have hTwo : 2 ^ (10 * q) ≤ (2 ^ 10) ^ ((s * 4) / 100) := by
        rw [← Nat.pow_mul]
        exact Nat.pow_le_pow_right (by decide) hDiv
      rw [hB, hC]
      calc 1500 ^ 400 * s ^ 5720 * (3 ^ 63) ^ (s * 4)
          < 2 ^ (10 * q) * (3 ^ 63) ^ (s * 4) := by
            apply Nat.mul_lt_mul_of_pos_right hA
            exact Nat.pow_pos (by decide)
        _ ≤ (2 ^ 10) ^ ((s * 4) / 100) * (3 ^ 63) ^ (s * 4) := Nat.mul_le_mul_right _ hTwo
        _ ≤ (2 ^ 100) ^ (s * 4) := hGain4
    exact hChain
  exact (Nat.pow_lt_pow_iff_left (by decide)).mp hPow

/-- **Second size comparison.** For `s ≥ 100000001`,
`1500^1000 * s^14300 * (3^1000)^s < (2^1586)^s`. -/
theorem second_size_comparison {s : Nat} (hs : 100000001 ≤ s) :
    1500 ^ 1000 * s ^ 14300 * (3 ^ 1000) ^ s < (2 ^ 1586) ^ s := by
  have hPoly := power_beats_polynomial_from (1500 ^ 4000) 57200 1500000
    (by decide) (step_condition_of_large 57200 1500000 (by decide))
  obtain ⟨q, hq⟩ : ∃ q, s / 10 = q := ⟨_, rfl⟩
  have hqLarge : 10000000 ≤ q := by
    rw [← hq]
    exact (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  have hM := hPoly q (by omega)
  have hsBound : s ≤ 10 * q + 99 := by
    have := Nat.div_add_mod s 10
    have hmod : s % 10 < 10 := Nat.mod_lt s (by decide)
    omega
  have hPow : (1500 ^ 1000 * s ^ 14300 * (3 ^ 1000) ^ s) ^ 4 < ((2 ^ 1586) ^ s) ^ 4 := by
    have hLeft : (1500 ^ 1000 * s ^ 14300 * (3 ^ 1000) ^ s) ^ 4 =
        1500 ^ 4000 * s ^ 57200 * ((3 ^ 1000) ^ s) ^ 4 := by
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
    rw [hLeft]
    have hSmall : s ^ 57200 ≤ (10 * q + 99) ^ 57200 := Nat.pow_le_pow_left hsBound _
    have hA : 1500 ^ 4000 * s ^ 57200 < 2 ^ q := by
      calc 1500 ^ 4000 * s ^ 57200 ≤ 1500 ^ 4000 * (10 * q + 99) ^ 57200 :=
            Nat.mul_le_mul_left _ hSmall
        _ < 2 ^ q := hM
    have hB : ((3 ^ 1000) ^ s) ^ 4 = (3 ^ 1000) ^ (s * 4) := by rw [← Nat.pow_mul]
    have hC : ((2 ^ 1586) ^ s) ^ 4 = (2 ^ 1586) ^ (s * 4) := by rw [← Nat.pow_mul]
    have hGain4 := gain_pow_div_mul_pow_le (2 ^ 10) (2 ^ 1586) (3 ^ 1000) 10 (s * 4) (by decide)
      block_second (by decide)
    have hDiv : q ≤ 10 * ((s * 4) / 10) := by
      have h2 : s / 10 ≤ (s * 4) / 10 := Nat.div_le_div_right (by omega)
      omega
    have hTwo : 2 ^ q ≤ (2 ^ 10) ^ ((s * 4) / 10) := by
      have h3 : (2 ^ 10) ^ ((s * 4) / 10) = 2 ^ (10 * ((s * 4) / 10)) := by
        rw [← Nat.pow_mul]
      rw [h3]
      exact Nat.pow_le_pow_right (by decide) hDiv
    rw [hB, hC]
    calc 1500 ^ 4000 * s ^ 57200 * (3 ^ 1000) ^ (s * 4)
        < 2 ^ q * (3 ^ 1000) ^ (s * 4) := by
          apply Nat.mul_lt_mul_of_pos_right hA
          exact Nat.pow_pos (by decide)
      _ ≤ (2 ^ 10) ^ ((s * 4) / 10) * (3 ^ 1000) ^ (s * 4) := Nat.mul_le_mul_right _ hTwo
      _ ≤ (2 ^ 1586) ^ (s * 4) := hGain4
  exact (Nat.pow_lt_pow_iff_left (by decide)).mp hPow

/-! ## Closed returns of odd terms -/

/-- Number of red shoots in a word. -/
def redShootCount : LimbWord → Nat
  | [] => 0
  | SegmentStep.shortStep :: rest => redShootCount rest + 1
  | SegmentStep.longStep :: rest => redShootCount rest

theorem redShootCount_append (first second : LimbWord) :
    redShootCount (first ++ second) = redShootCount first + redShootCount second := by
  induction first with
  | nil => simp [redShootCount]
  | cons shoot rest ih =>
    cases shoot <;> simp [redShootCount, ih] <;> omega

theorem redShootCount_replicate_short (count : Nat) :
    redShootCount (List.replicate count SegmentStep.shortStep) = count := by
  induction count with
  | zero => rfl
  | succ count ih => rw [List.replicate_succ, redShootCount, ih]

theorem redShootCount_replicate_long (count : Nat) :
    redShootCount (List.replicate count SegmentStep.longStep) = 0 := by
  induction count with
  | zero => rfl
  | succ count ih => rw [List.replicate_succ, redShootCount, ih]

theorem redShootCount_le_length (word : LimbWord) : redShootCount word ≤ word.length := by
  induction word with
  | nil => simp [redShootCount]
  | cons shoot rest ih =>
    cases shoot <;> simp [redShootCount] <;> omega

/-- A forward chain of odd steps: consecutive nodes satisfy `3 * source + 1 = 2^valuation * target`,
and the valuations are listed alongside. -/
inductive OddStepChain : List Nat → List Nat → Prop
  | single (node : Nat) : OddStepChain [node] []
  | step {source target : Nat} {nodes valuations : List Nat} (valuation : Nat) :
      3 * source + 1 = 2 ^ valuation * target →
      OddStepChain (source :: nodes) valuations →
      OddStepChain (target :: source :: nodes) (valuation :: valuations)

/-- A closed return of odd terms: a chain whose last node returns to its first node. -/
def ClosedOddReturn (nodes valuations : List Nat) : Prop :=
  ∃ first rest, nodes = first :: rest ++ [first] ∧ OddStepChain nodes valuations

/-- Every listed node is odd, at least 3, and at least `leastOdd`, and `leastOdd` is listed. -/
def LeastOddOf (nodes : List Nat) (leastOdd : Nat) : Prop :=
  leastOdd ∈ nodes ∧ ∀ node ∈ nodes, node % 2 = 1 ∧ 3 ≤ node ∧ leastOdd ≤ node

/-- **Published bounds of Simons and de Weger**, Acta Arithmetica 117 (2005),
updated version 1.44 (31 August 2010), applied to a nontrivial closed return of odd terms.

* Corollary 2 (page 3): the number of odd terms `K > 9.0240 * 10^8`, weakened here to `K > 10^8`.
* Corollary 13 (page 11): `xmin < m * exp (13.3 * (0.46057 + log K))`, with at most `K` local
  minima `m`, and `exp (13.3 * 0.46057) < 500`, weakened here to the integer form
  `leastOdd^10 < 500^10 * K^143`, that is `leastOdd < 500 * K^14.3`.

The return is nontrivial when some listed node differs from 1. The hypothesis is passed
explicitly and is not declared as an axiom. -/
def SimonsDeWegerClosedReturnBounds : Prop :=
  ∀ (nodes valuations : List Nat) (leastOdd : Nat),
    ClosedOddReturn nodes valuations →
    (∀ valuation ∈ valuations, 1 ≤ valuation) →
    LeastOddOf nodes leastOdd →
    (∃ node ∈ nodes, node ≠ 1) →
    valuations.length > 100000000 ∧
    leastOdd ^ 10 < 500 ^ 10 * valuations.length ^ 143

/-- The nodes visited by a walk, from its start to its finish. -/
inductive WalkNodes : LimbWord → Nat → Nat → List Nat → Prop
  | stay (node : Nat) : WalkNodes [] node node [node]
  | greenShoot {rest : LimbWord} {node nextNode finish : Nat} {nodes : List Nat} :
      3 * nextNode + 1 = 4 * node →
      WalkNodes rest nextNode finish nodes →
      WalkNodes (SegmentStep.longStep :: rest) node finish (node :: nodes)
  | redShoot {rest : LimbWord} {node nextNode finish : Nat} {nodes : List Nat} :
      3 * nextNode + 1 = 2 * node →
      WalkNodes rest nextNode finish nodes →
      WalkNodes (SegmentStep.shortStep :: rest) node finish (node :: nodes)

theorem walkNodes_exists : ∀ (word : LimbWord) (start finish : Nat),
    WalksTo word start finish → ∃ nodes, WalkNodes word start finish nodes := by
  intro word
  induction word with
  | nil =>
    intro start finish hWalk
    cases hWalk
    exact ⟨[start], WalkNodes.stay start⟩
  | cons shoot rest ih =>
    intro start finish hWalk
    cases hWalk with
    | greenShoot hStep hRest =>
      obtain ⟨nodes, hNodes⟩ := ih _ _ hRest
      exact ⟨_ :: nodes, WalkNodes.greenShoot hStep hNodes⟩
    | redShoot hStep hRest =>
      obtain ⟨nodes, hNodes⟩ := ih _ _ hRest
      exact ⟨_ :: nodes, WalkNodes.redShoot hStep hNodes⟩

/-- The valuations of the forward odd steps that retrace a walk, in forward order. -/
def forwardValuations : LimbWord → List Nat
  | [] => []
  | shoot :: rest => doublingCost shoot :: forwardValuations rest

theorem forwardValuations_length (word : LimbWord) :
    (forwardValuations word).length = word.length := by
  induction word with
  | nil => rfl
  | cons shoot rest ih => simp [forwardValuations, ih]

theorem forwardValuations_append (first second : LimbWord) :
    forwardValuations (first ++ second) = forwardValuations first ++ forwardValuations second := by
  induction first with
  | nil => simp [forwardValuations]
  | cons shoot rest ih => simp [forwardValuations, ih]

theorem walkNodes_head : ∀ {word : LimbWord} {start finish : Nat} {nodes : List Nat},
    WalkNodes word start finish nodes → ∃ tail, nodes = start :: tail := by
  intro word start finish nodes hNodes
  cases hNodes with
  | stay => exact ⟨[], rfl⟩
  | greenShoot => exact ⟨_, rfl⟩
  | redShoot => exact ⟨_, rfl⟩

/-- A walk, read backwards, is a forward chain of odd steps. The node list of the walk is
already in backward order. -/
theorem walkNodes_chain : ∀ {word : LimbWord} {start finish : Nat} {nodes : List Nat},
    WalkNodes word start finish nodes →
    OddStepChain nodes (forwardValuations word) := by
  intro word
  induction word with
  | nil =>
    intro start finish nodes hNodes
    cases hNodes
    exact OddStepChain.single start
  | cons shoot rest ih =>
    intro start finish nodes hNodes
    cases hNodes with
    | @greenShoot rest node nextNode finish tail hStep hRest =>
      have hChain := ih hRest
      obtain ⟨tailRest, hTail⟩ := walkNodes_head hRest
      have hFour : (4 : Nat) = 2 ^ 2 := rfl
      rw [hFour] at hStep
      have hCost : doublingCost SegmentStep.longStep = 2 := rfl
      simp only [forwardValuations, hCost]
      have hNodesEq : start :: tail = start :: nextNode :: tailRest := by
        rw [← hTail]
      rw [hTail] at hChain
      rw [hNodesEq]
      exact OddStepChain.step 2 hStep hChain
    | @redShoot rest node nextNode finish tail hStep hRest =>
      have hChain := ih hRest
      obtain ⟨tailRest, hTail⟩ := walkNodes_head hRest
      have hTwo : (2 : Nat) = 2 ^ 1 := rfl
      rw [hTwo] at hStep
      have hCost : doublingCost SegmentStep.shortStep = 1 := rfl
      simp only [forwardValuations, hCost]
      have hNodesEq : start :: tail = start :: nextNode :: tailRest := by
        rw [← hTail]
      rw [hTail] at hChain
      rw [hNodesEq]
      exact OddStepChain.step 1 hStep hChain

/-- Appending the source of one more forward step at the end of a chain, when the chain
ends at the target of that step. -/
theorem chain_append_source : ∀ {nodes valuations : List Nat},
    OddStepChain nodes valuations →
    ∀ (source target valuation : Nat),
      nodes.getLast? = some target →
      3 * source + 1 = 2 ^ valuation * target →
      OddStepChain (nodes ++ [source]) (valuations ++ [valuation]) := by
  intro nodes valuations hChain
  induction hChain with
  | single node =>
    intro source target valuation hLast hStep
    simp at hLast
    subst hLast
    exact OddStepChain.step valuation hStep (OddStepChain.single source)
  | @step source0 target0 nodes0 valuations0 valuation0 hStep0 hRest ih =>
    intro source target valuation hLast hStep
    have hLastRest : (source0 :: nodes0).getLast? = some target := by
      simpa using hLast
    have ihRest := ih source target valuation hLastRest hStep
    have := OddStepChain.step valuation0 hStep0 ihRest
    simpa using this

/-- The node list of a walk ends at the finish. -/
theorem walkNodes_last : ∀ {word : LimbWord} {start finish : Nat} {nodes : List Nat},
    WalkNodes word start finish nodes → nodes.getLast? = some finish := by
  intro word
  induction word with
  | nil =>
    intro start finish nodes hNodes
    cases hNodes
    rfl
  | cons shoot rest ih =>
    intro start finish nodes hNodes
    cases hNodes with
    | greenShoot hStep hRest =>
      have := ih hRest
      obtain ⟨tailRest, hTail⟩ := walkNodes_head hRest
      rw [hTail] at this ⊢
      simpa using this
    | redShoot hStep hRest =>
      have := ih hRest
      obtain ⟨tailRest, hTail⟩ := walkNodes_head hRest
      rw [hTail] at this ⊢
      simpa using this

/-- Splitting off the last shoot of a nonempty walk. -/
theorem walksTo_last_shoot : ∀ (word : LimbWord) (start finish : Nat),
    WalksTo word start finish → word ≠ [] →
    ∃ (init : LimbWord) (shoot : SegmentStep) (before : Nat),
      word = init ++ [shoot] ∧ WalksTo init start before ∧
      ((shoot = SegmentStep.shortStep ∧ 3 * finish + 1 = 2 * before) ∨
       (shoot = SegmentStep.longStep ∧ 3 * finish + 1 = 4 * before)) := by
  intro word
  induction word with
  | nil =>
    intro start finish hWalk hNe
    exact absurd rfl hNe
  | cons shoot rest ih =>
    intro start finish hWalk _
    cases hWalk with
    | @greenShoot _ _ nextNode _ hStep hRest =>
      by_cases hRestNil : rest = []
      · subst hRestNil
        cases hRest
        exact ⟨[], SegmentStep.longStep, start, rfl, WalksTo.stay start, Or.inr ⟨rfl, hStep⟩⟩
      · obtain ⟨init, lastShoot, before, hEq, hInit, hLast⟩ := ih nextNode finish hRest hRestNil
        refine ⟨SegmentStep.longStep :: init, lastShoot, before, by simp [hEq], ?_, hLast⟩
        exact WalksTo.greenShoot hStep hInit
    | @redShoot _ _ nextNode _ hStep hRest =>
      by_cases hRestNil : rest = []
      · subst hRestNil
        cases hRest
        exact ⟨[], SegmentStep.shortStep, start, rfl, WalksTo.stay start, Or.inl ⟨rfl, hStep⟩⟩
      · obtain ⟨init, lastShoot, before, hEq, hInit, hLast⟩ := ih nextNode finish hRest hRestNil
        refine ⟨SegmentStep.shortStep :: init, lastShoot, before, by simp [hEq], ?_, hLast⟩
        exact WalksTo.redShoot hStep hInit

/-- The combined step: planting after the last shoot, `3 * seed + 1 = 2^(cost + 2) * before`. -/
theorem combined_step_valuation {seed bearer before : Nat} {shoot : SegmentStep}
    (hSeed : seed = 4 * bearer + 1)
    (hLast : (shoot = SegmentStep.shortStep ∧ 3 * bearer + 1 = 2 * before) ∨
       (shoot = SegmentStep.longStep ∧ 3 * bearer + 1 = 4 * before)) :
    3 * seed + 1 = 2 ^ (doublingCost shoot + 2) * before := by
  rcases hLast with ⟨_, hRed⟩ | ⟨_, hGreen⟩
  · have hCost : doublingCost shoot = 1 := by rw [‹shoot = SegmentStep.shortStep›]; rfl
    rw [hCost, hSeed]
    have : (2 : Nat) ^ (1 + 2) = 8 := rfl
    rw [this]
    omega
  · have hCost : doublingCost shoot = 2 := by rw [‹shoot = SegmentStep.longStep›]; rfl
    rw [hCost, hSeed]
    have : (2 : Nat) ^ (2 + 2) = 16 := rfl
    rw [this]
    omega

/-- Node lists respect appending one shoot. -/
theorem walkNodes_append_shoot : ∀ {word : LimbWord} {start finish : Nat} {nodes : List Nat},
    WalkNodes word start finish nodes →
    ∀ (shoot : SegmentStep) (next : Nat),
      ((shoot = SegmentStep.shortStep ∧ 3 * next + 1 = 2 * finish) ∨
       (shoot = SegmentStep.longStep ∧ 3 * next + 1 = 4 * finish)) →
      WalkNodes (word ++ [shoot]) start next (nodes ++ [next]) := by
  intro word
  induction word with
  | nil =>
    intro start finish nodes hNodes shoot next hStep
    cases hNodes
    rcases hStep with ⟨hS, hRed⟩ | ⟨hS, hGreen⟩
    · subst hS
      exact WalkNodes.redShoot hRed (WalkNodes.stay next)
    · subst hS
      exact WalkNodes.greenShoot hGreen (WalkNodes.stay next)
  | cons head rest ih =>
    intro start finish nodes hNodes shoot next hStep
    cases hNodes with
    | greenShoot hFirst hRest =>
      exact WalkNodes.greenShoot hFirst (ih hRest shoot next hStep)
    | redShoot hFirst hRest =>
      exact WalkNodes.redShoot hFirst (ih hRest shoot next hStep)

/-- A walk has only one node list. -/
theorem walkNodes_unique : ∀ {word : LimbWord} {start finish : Nat} {first second : List Nat},
    WalkNodes word start finish first → WalkNodes word start finish second → first = second := by
  intro word
  induction word with
  | nil =>
    intro start finish first second hFirst hSecond
    cases hFirst
    cases hSecond
    rfl
  | cons head rest ih =>
    intro start finish first second hFirst hSecond
    cases hFirst with
    | @greenShoot _ _ nextFirst _ _ hStep1 hRest1 =>
      cases hSecond with
      | @greenShoot _ _ nextSecond _ _ hStep2 hRest2 =>
        have hNext : nextFirst = nextSecond := by omega
        subst hNext
        rw [ih hRest1 hRest2]
    | @redShoot _ _ nextFirst _ _ hStep1 hRest1 =>
      cases hSecond with
      | @redShoot _ _ nextSecond _ _ hStep2 hRest2 =>
        have hNext : nextFirst = nextSecond := by omega
        subst hNext
        rw [ih hRest1 hRest2]

/-- A walk determines its node list uniquely, and the list of an appended shoot ends with the new finish. -/
theorem walkNodes_split_last {word init : LimbWord} {shoot : SegmentStep}
    {start before finish : Nat} {nodesInit nodes : List Nat}
    (hWord : word = init ++ [shoot])
    (hInit : WalkNodes init start before nodesInit)
    (hNodes : WalkNodes word start finish nodes)
    (hStep : (shoot = SegmentStep.shortStep ∧ 3 * finish + 1 = 2 * before) ∨
       (shoot = SegmentStep.longStep ∧ 3 * finish + 1 = 4 * before)) :
    nodes = nodesInit ++ [finish] := by
  subst hWord
  have hAppend := walkNodes_append_shoot hInit shoot finish hStep
  exact walkNodes_unique hNodes hAppend

/-- The planted seed differs from its bearer. -/
theorem planted_seed_ne_bearer {seed bearer : Nat} (hSeed : seed = 4 * bearer + 1) : seed ≠ bearer := by
  omega

/-- **The closed return of a self-graft.** A walk from the planted seed `4 * bearer + 1` to the
bearer, with its last shoot combined with planting, is a closed return of odd terms. Its number of
odd steps equals the number of shoots from the seed to the bearer. The returned list `nodesInit`
is the node list from the seed to the node before the bearer, and the closed list is
`nodesInit ++ [seed]`. -/
theorem selfGraft_closed_return {word : LimbWord} {seed bearer : Nat}
    (hWalk : WalksTo word seed bearer)
    (hSeed : seed = 4 * bearer + 1) :
    ∃ (nodesInit valuations : List Nat) (before : Nat) (init : LimbWord) (shoot : SegmentStep),
      ClosedOddReturn (nodesInit ++ [seed]) valuations ∧
      valuations.length = word.length ∧
      word = init ++ [shoot] ∧
      WalksTo init seed before ∧
      WalkNodes init seed before nodesInit ∧
      valuations = forwardValuations init ++ [doublingCost shoot + 2] ∧
      ((shoot = SegmentStep.shortStep ∧ 3 * bearer + 1 = 2 * before) ∨
       (shoot = SegmentStep.longStep ∧ 3 * bearer + 1 = 4 * before)) := by
  have hNe : word ≠ [] := by
    intro hNil
    subst hNil
    cases hWalk
    exact planted_seed_ne_bearer hSeed rfl
  obtain ⟨init, shoot, before, hWord, hInit, hLast⟩ := walksTo_last_shoot word seed bearer hWalk hNe
  obtain ⟨nodesInit, hNodesInit⟩ := walkNodes_exists init seed before hInit
  have hChain := walkNodes_chain hNodesInit
  have hLastNode : nodesInit.getLast? = some before := walkNodes_last hNodesInit
  have hCombined := combined_step_valuation hSeed hLast
  have hClosedChain := chain_append_source hChain seed before (doublingCost shoot + 2) hLastNode hCombined
  obtain ⟨tailInit, hHead⟩ := walkNodes_head hNodesInit
  refine ⟨nodesInit, forwardValuations init ++ [doublingCost shoot + 2], before, init, shoot,
    ?_, ?_, hWord, hInit, hNodesInit, rfl, hLast⟩
  · refine ⟨seed, tailInit, ?_, hClosedChain⟩
    rw [hHead]
  · rw [List.length_append, forwardValuations_length]
    have hLen : word.length = init.length + 1 := by rw [hWord]; simp
    simp [hLen]

/-- Every valuation read from a walk is 1 or 2. -/
theorem forwardValuations_one_or_two : ∀ (word : LimbWord),
    ∀ valuation ∈ forwardValuations word, valuation = 1 ∨ valuation = 2 := by
  intro word
  induction word with
  | nil =>
    intro valuation hMem
    simp [forwardValuations] at hMem
  | cons shoot rest ih =>
    intro valuation hMem
    simp only [forwardValuations, List.mem_cons] at hMem
    rcases hMem with hHead | hRest
    · subst hHead
      cases shoot
      · exact Or.inl rfl
      · exact Or.inr rfl
    · exact ih valuation hRest

/-- Number of one-halving valuations in a list. -/
def oneHalvingCount : List Nat → Nat
  | [] => 0
  | valuation :: rest => (if valuation = 1 then 1 else 0) + oneHalvingCount rest

theorem oneHalvingCount_append (first second : List Nat) :
    oneHalvingCount (first ++ second) = oneHalvingCount first + oneHalvingCount second := by
  induction first with
  | nil => simp [oneHalvingCount]
  | cons valuation rest ih =>
    simp [oneHalvingCount, ih]
    omega

/-- The one-halving valuations of a walk are exactly its red shoots. -/
theorem oneHalvingCount_forwardValuations (word : LimbWord) :
    oneHalvingCount (forwardValuations word) = redShootCount word := by
  induction word with
  | nil => rfl
  | cons shoot rest ih =>
    cases shoot <;> simp [forwardValuations, oneHalvingCount, redShootCount, doublingCost, ih] <;> omega

/-- A green or red shoot keeps an odd node odd. -/
theorem walkNodes_odd : ∀ {word : LimbWord} {start finish : Nat} {nodes : List Nat},
    WalkNodes word start finish nodes → start % 2 = 1 → ∀ node ∈ nodes, node % 2 = 1 := by
  intro word
  induction word with
  | nil =>
    intro start finish nodes hNodes hOdd node hMem
    cases hNodes
    simp at hMem
    subst hMem
    exact hOdd
  | cons shoot rest ih =>
    intro start finish nodes hNodes hOdd node hMem
    cases hNodes with
    | @greenShoot _ _ nextNode _ _ hStep hRest =>
      simp only [List.mem_cons] at hMem
      rcases hMem with hHead | hTail
      · subst hHead
        exact hOdd
      · exact ih hRest (by omega) node hTail
    | @redShoot _ _ nextNode _ _ hStep hRest =>
      simp only [List.mem_cons] at hMem
      rcases hMem with hHead | hTail
      · subst hHead
        exact hOdd
      · exact ih hRest (by omega) node hTail

/-- One is sent to one by the forward odd step. -/
theorem forward_step_from_one {valuation target : Nat}
    (hStep : 3 * 1 + 1 = 2 ^ valuation * target) (hOdd : target % 2 = 1) : target = 1 := by
  have h4 : 2 ^ valuation * target = 4 := by omega
  by_cases hV : valuation = 0
  · subst hV
    simp at h4
    omega
  · by_cases hV1 : valuation = 1
    · subst hV1
      simp at h4
      omega
    · have hGe : 2 ≤ valuation := by omega
      have hDvd : 4 ∣ 2 ^ valuation := by
        have : (4 : Nat) = 2 ^ 2 := rfl
        rw [this]
        exact Nat.pow_dvd_pow 2 hGe
      have hPow : 4 ≤ 2 ^ valuation := by
        have : (4 : Nat) = 2 ^ 2 := rfl
        rw [this]
        exact Nat.pow_le_pow_right (by decide) hGe
      have hTargetPos : 1 ≤ target := by omega
      have hMul : 2 ^ valuation * 1 ≤ 2 ^ valuation * target := Nat.mul_le_mul_left _ hTargetPos
      have hTargetLe : target ≤ 1 := by
        by_cases hBig : 2 ≤ target
        · have : 2 ^ valuation * 2 ≤ 2 ^ valuation * target := Nat.mul_le_mul_left _ hBig
          omega
        · omega
      omega

/-- In a forward chain of odd nodes, if one occurs then the head (the latest node) is one. -/
theorem chain_one_mem_head_one : ∀ {nodes valuations : List Nat},
    OddStepChain nodes valuations →
    (∀ node ∈ nodes, node % 2 = 1) →
    1 ∈ nodes →
    nodes.head? = some 1 := by
  intro nodes valuations hChain
  induction hChain with
  | single node =>
    intro hOdd hMem
    simp at hMem
    subst hMem
    rfl
  | @step source target nodes0 valuations0 valuation hStep hRest ih =>
    intro hOdd hMem
    simp only [List.mem_cons] at hMem
    rcases hMem with hHead | hTail
    · subst hHead
      rfl
    · have hRestOdd : ∀ node ∈ source :: nodes0, node % 2 = 1 := by
        intro node hNode
        exact hOdd node (List.mem_cons_of_mem _ hNode)
      have hHeadRest := ih hRestOdd (by simpa using hTail)
      -- head of source :: nodes0 is source, so source = 1
      have hSource : source = 1 := by
        simpa using hHeadRest
      subst hSource
      have hTargetOdd : target % 2 = 1 := hOdd target (by simp)
      have hTarget : target = 1 := forward_step_from_one hStep hTargetOdd
      subst hTarget
      rfl

/-- A nonempty list of natural numbers has a least element. -/
theorem exists_least_member : ∀ (nodes : List Nat), nodes ≠ [] →
    ∃ least, least ∈ nodes ∧ ∀ node ∈ nodes, least ≤ node := by
  intro nodes
  induction nodes with
  | nil =>
    intro hNe
    exact absurd rfl hNe
  | cons head rest ih =>
    intro _
    by_cases hRest : rest = []
    · subst hRest
      exact ⟨head, by simp, by intro node hMem; simp at hMem; omega⟩
    · obtain ⟨least, hMem, hLe⟩ := ih hRest
      by_cases hHead : head ≤ least
      · refine ⟨head, by simp, ?_⟩
        intro node hNode
        simp only [List.mem_cons] at hNode
        rcases hNode with hEq | hIn
        · omega
        · have := hLe node hIn
          omega
      · refine ⟨least, by simp [hMem], ?_⟩
        intro node hNode
        simp only [List.mem_cons] at hNode
        rcases hNode with hEq | hIn
        · omega
        · exact hLe node hIn

/-- If a chain ends at one, and all nodes are odd, then every node is one. -/
theorem chain_ends_one_all_one : ∀ {nodes valuations : List Nat},
    OddStepChain nodes valuations →
    (∀ node ∈ nodes, node % 2 = 1) →
    nodes.getLast? = some 1 →
    ∀ node ∈ nodes, node = 1 := by
  intro nodes valuations hChain
  induction hChain with
  | single node =>
    intro hOdd hLast nodeIn hMem
    simp at hLast
    simp at hMem
    omega
  | @step source target nodes0 valuations0 valuation hStep hRest ih =>
    intro hOdd hLast nodeIn hMem
    have hLastRest : (source :: nodes0).getLast? = some 1 := by
      simpa using hLast
    have hRestOdd : ∀ node ∈ source :: nodes0, node % 2 = 1 := by
      intro node hNode
      exact hOdd node (List.mem_cons_of_mem _ hNode)
    have hAll := ih hRestOdd hLastRest
    have hSource : source = 1 := hAll source (by simp)
    subst hSource
    have hTargetOdd : target % 2 = 1 := hOdd target (by simp)
    have hTarget : target = 1 := forward_step_from_one hStep hTargetOdd
    simp only [List.mem_cons] at hMem
    rcases hMem with hEq | hIn
    · omega
    · exact hAll nodeIn (by simpa using hIn)

/-- In the closed return of a self-graft whose seed is at least 5, no node is 1. -/
theorem closed_return_no_one {nodes valuations : List Nat} {seed : Nat}
    (hClosed : ClosedOddReturn nodes valuations)
    (hOdd : ∀ node ∈ nodes, node % 2 = 1)
    (hSeedMem : seed ∈ nodes)
    (hSeed : 5 ≤ seed) :
    1 ∉ nodes := by
  intro hOne
  obtain ⟨first, rest, hNodes, hChain⟩ := hClosed
  have hHead := chain_one_mem_head_one hChain hOdd hOne
  rw [hNodes] at hHead
  simp at hHead
  subst hHead
  have hLast : nodes.getLast? = some 1 := by
    rw [hNodes]
    exact List.getLast?_concat
  have hAll := chain_ends_one_all_one hChain hOdd hLast
  have := hAll seed hSeedMem
  omega

theorem mem_append_singleton {node seed : Nat} {nodes : List Nat}
    (h : node ∈ nodes ++ [seed]) : node ∈ nodes ∨ node = seed := by
  simpa using (List.mem_append.mp h)

/-- The closed return of a self-graft with bearer at least 1 has a least odd node at least 3,
and every valuation is at least 1. -/
theorem selfGraft_closed_return_least {word : LimbWord} {seed bearer : Nat}
    (hWalk : WalksTo word seed bearer)
    (hSeed : seed = 4 * bearer + 1)
    (hBearer : 1 ≤ bearer) :
    ∃ (nodes valuations : List Nat) (leastOdd before : Nat) (init : LimbWord) (shoot : SegmentStep),
      ClosedOddReturn nodes valuations ∧
      valuations.length = word.length ∧
      LeastOddOf nodes leastOdd ∧
      (∃ node ∈ nodes, node ≠ 1) ∧
      (∀ valuation ∈ valuations, 1 ≤ valuation) ∧
      word = init ++ [shoot] ∧
      WalksTo init seed before ∧
      seed ∈ nodes ∧
      (∀ node ∈ nodes, node ≤ seed ∨ True) := by
  obtain ⟨nodesInit, valuations, before, init, shoot, hClosed, hLen, hWord, hInit, hNodesInit, hVals, hLast⟩ :=
    selfGraft_closed_return hWalk hSeed
  have hSeedOdd : seed % 2 = 1 := by omega
  have hOddInit : ∀ node ∈ nodesInit, node % 2 = 1 := walkNodes_odd hNodesInit hSeedOdd
  have hOdd : ∀ node ∈ nodesInit ++ [seed], node % 2 = 1 := by
    intro node hMem
    rcases mem_append_singleton hMem with hIn | hEq
    · exact hOddInit node hIn
    · subst hEq
      exact hSeedOdd
  have hSeedMem : seed ∈ nodesInit ++ [seed] := by simp
  have hSeedGe : 5 ≤ seed := by omega
  have hNoOne := closed_return_no_one hClosed hOdd hSeedMem hSeedGe
  have hNe : nodesInit ++ [seed] ≠ [] := by simp
  obtain ⟨leastOdd, hLeastMem, hLeastLe⟩ := exists_least_member _ hNe
  refine ⟨nodesInit ++ [seed], valuations, leastOdd, before, init, shoot, hClosed, hLen, ?_, ?_, ?_,
    hWord, hInit, hSeedMem, ?_⟩
  · refine ⟨hLeastMem, ?_⟩
    intro node hMem
    have hOddNode := hOdd node hMem
    have hNotOne : node ≠ 1 := fun hEq => hNoOne (hEq ▸ hMem)
    have hPos : 1 ≤ node := by omega
    exact ⟨hOddNode, by omega, hLeastLe node hMem⟩
  · exact ⟨seed, hSeedMem, by omega⟩
  · intro valuation hMem
    rw [hVals, List.mem_append] at hMem
    rcases hMem with hIn | hEq
    · rcases forwardValuations_one_or_two init valuation hIn with h1 | h2 <;> omega
    · simp at hEq
      omega
  · intro node _
    exact Or.inr trivial

/-- Product of a list of natural numbers. -/
def listProductNat : List Nat → Nat
  | [] => 1
  | value :: rest => value * listProductNat rest

theorem listProductNat_append (first second : List Nat) :
    listProductNat (first ++ second) = listProductNat first * listProductNat second := by
  induction first with
  | nil => simp [listProductNat]
  | cons value rest ih => simp [listProductNat, ih, Nat.mul_assoc]

/-- Product of the valuations as powers of two. -/
def valuationPower : List Nat → Nat
  | [] => 1
  | valuation :: rest => 2 ^ valuation * valuationPower rest

theorem valuationPower_append (first second : List Nat) :
    valuationPower (first ++ second) = valuationPower first * valuationPower second := by
  induction first with
  | nil => simp [valuationPower]
  | cons valuation rest ih => simp [valuationPower, ih, Nat.mul_assoc]

theorem valuationPower_eq_two_pow_sum : ∀ valuations : List Nat,
    valuationPower valuations = 2 ^ valuations.sum := by
  intro valuations
  induction valuations with
  | nil => rfl
  | cons valuation rest ih =>
    simp [valuationPower, ih, Nat.pow_add]

/-- The product identity of a chain: the product of `3 * source + 1` over the sources
equals the product of the powers of two times the product of the targets. -/
theorem chain_product_identity : ∀ {nodes valuations : List Nat},
    OddStepChain nodes valuations →
    listProductNat (nodes.tail.map (fun source => 3 * source + 1)) =
      valuationPower valuations * listProductNat nodes.dropLast := by
  intro nodes valuations hChain
  induction hChain with
  | single node =>
    simp [listProductNat, valuationPower]
  | @step source target nodes0 valuations0 valuation hStep hRest ih =>
    have hDrop : (target :: source :: nodes0).dropLast = target :: (source :: nodes0).dropLast :=
      List.dropLast_cons_cons
    simp only [List.tail_cons, List.map_cons, listProductNat, valuationPower]
    rw [hDrop]
    have ihRest := ih
    simp only [List.tail_cons] at ihRest
    rw [ihRest, hStep]
    simp only [listProductNat]
    simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-- If every listed source is at least 3, then `3 * (3 * source + 1) ≤ 10 * source`. -/
theorem three_mul_step_le {source : Nat} (hGe : 3 ≤ source) :
    3 * (3 * source + 1) ≤ 10 * source := by
  omega

/-- Product bound for a chain whose sources are all at least 3. -/
theorem chain_source_product_bound : ∀ {nodes valuations : List Nat},
    OddStepChain nodes valuations →
    (∀ node ∈ nodes.tail, 3 ≤ node) →
    3 ^ valuations.length * listProductNat (nodes.tail.map (fun source => 3 * source + 1)) ≤
      10 ^ valuations.length * listProductNat nodes.tail := by
  intro nodes valuations hChain
  induction hChain with
  | single node =>
    intro _
    simp [listProductNat]
  | @step source target nodes0 valuations0 valuation hStep hRest ih =>
    intro hGe
    have hSource : 3 ≤ source := hGe source (by simp)
    have hRestGe : ∀ node ∈ (source :: nodes0).tail, 3 ≤ node := by
      intro node hMem
      exact hGe node (by simp only [List.tail_cons] at hMem ⊢; exact List.mem_cons_of_mem _ hMem)
    have ihRest := ih hRestGe
    have hLocal := three_mul_step_le hSource
    simp only [List.tail_cons, List.map_cons, listProductNat, List.length_cons]
    rw [Nat.pow_succ, Nat.pow_succ]
    calc 3 ^ valuations0.length * 3 * ((3 * source + 1) * listProductNat (nodes0.map (fun source => 3 * source + 1)))
        = (3 * (3 * source + 1)) * (3 ^ valuations0.length * listProductNat (nodes0.map (fun source => 3 * source + 1))) := by
          simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ (10 * source) * (10 ^ valuations0.length * listProductNat nodes0) :=
          Nat.mul_le_mul hLocal ihRest
      _ = 10 ^ valuations0.length * 10 * (source * listProductNat nodes0) := by
          simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem dropLast_append_last : ∀ (xs : List Nat) (last : Nat),
    (xs ++ [last]).dropLast = xs := by
  intro xs
  induction xs with
  | nil =>
    intro last
    rfl
  | cons head tail ih =>
    intro last
    cases tail with
    | nil => rfl
    | cons next more =>
      rw [List.cons_append, List.cons_append, List.dropLast_cons_cons]
      rw [← List.cons_append, ih last]

theorem dropLast_append_singleton (rest : List Nat) (first : Nat) :
    (first :: (rest ++ [first])).dropLast = first :: rest := by
  rw [← List.cons_append, dropLast_append_last]

/-- For a closed return, the sources and the targets have the same product. -/
theorem closed_return_tail_product_eq_dropLast {nodes valuations : List Nat}
    (hClosed : ClosedOddReturn nodes valuations) :
    listProductNat nodes.tail = listProductNat nodes.dropLast := by
  obtain ⟨first, rest, hNodes, _⟩ := hClosed
  rw [hNodes]
  simp [List.tail]
  -- dropLast of first :: rest ++ [first] = first :: rest
  rw [dropLast_append_singleton]
  -- product of rest ++ [first] = product of first :: rest
  rw [listProductNat_append]
  simp [listProductNat, Nat.mul_comm]

theorem listProductNat_pos_of_ge_three : ∀ (nodes : List Nat),
    (∀ node ∈ nodes, 3 ≤ node) → 0 < listProductNat nodes := by
  intro nodes
  induction nodes with
  | nil =>
    intro _
    simp [listProductNat]
  | cons node rest ih =>
    intro hGe
    simp only [listProductNat]
    exact Nat.mul_pos (by have := hGe node (by simp); omega)
      (ih (fun n hn => hGe n (List.mem_cons_of_mem _ hn)))

/-- **Product bound for a closed return.** If every source is at least 3,
`3^steps * 2^(total halvings) ≤ 10^steps`. -/
theorem closed_return_product_bound {nodes valuations : List Nat}
    (hClosed : ClosedOddReturn nodes valuations)
    (hGe : ∀ node ∈ nodes, 3 ≤ node) :
    3 ^ valuations.length * valuationPower valuations ≤ 10 ^ valuations.length := by
  obtain ⟨_, _, _, hChain⟩ := id hClosed
  have hSources : ∀ node ∈ nodes.tail, 3 ≤ node := by
    intro node hMem
    exact hGe node (List.mem_of_mem_tail hMem)
  have hBound := chain_source_product_bound hChain hSources
  have hId := chain_product_identity hChain
  have hEq := closed_return_tail_product_eq_dropLast hClosed
  rw [hId, ← hEq] at hBound
  have hPos : 0 < listProductNat nodes.tail := listProductNat_pos_of_ge_three _ hSources
  have hBound' : (3 ^ valuations.length * valuationPower valuations) * listProductNat nodes.tail ≤
      10 ^ valuations.length * listProductNat nodes.tail := by
    simpa [Nat.mul_assoc] using hBound
  exact Nat.le_of_mul_le_mul_right hBound' hPos

theorem forwardValuations_sum (word : LimbWord) :
    (forwardValuations word).sum = totalDoublings word := by
  induction word with
  | nil => rfl
  | cons shoot rest ih =>
    simp [forwardValuations, totalDoublings, ih]

theorem redShootCount_append_shoot (word : LimbWord) (shoot : SegmentStep) :
    redShootCount (word ++ [shoot]) =
      redShootCount word + (if shoot = SegmentStep.shortStep then 1 else 0) := by
  rw [redShootCount_append]
  cases shoot <;> simp [redShootCount]

/-- Total halvings of the closed return: the doublings from the seed to the node before the bearer,
plus the combined valuation. -/
theorem closed_return_halving_sum {init : LimbWord} {shoot : SegmentStep} :
    (forwardValuations init ++ [doublingCost shoot + 2]).sum =
      totalDoublings (init ++ [shoot]) + 2 := by
  rw [List.sum_append, forwardValuations_sum]
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
  rw [totalDoublings_append]
  simp [totalDoublings]
  omega

/-- One forward step changes the node plus one by the factor `3/2` when the valuation is one,
and does not increase it otherwise, provided the valuation is at least one. -/
theorem forward_step_plus_one {valuation source target : Nat}
    (hStep : 3 * source + 1 = 2 ^ valuation * target)
    (hVal : 1 ≤ valuation) :
    (valuation = 1 ∧ 2 * (target + 1) = 3 * (source + 1)) ∨
    (2 ≤ valuation ∧ target + 1 ≤ source + 1) := by
  by_cases hOne : valuation = 1
  · subst hOne
    left
    refine ⟨rfl, ?_⟩
    simp at hStep
    omega
  · right
    have hTwo : 2 ≤ valuation := by omega
    refine ⟨hTwo, ?_⟩
    have hPow : 4 ≤ 2 ^ valuation := by
      have : (4 : Nat) = 2 ^ 2 := rfl
      rw [this]
      exact Nat.pow_le_pow_right (by decide) hTwo
    have hMul : 4 * target ≤ 2 ^ valuation * target := Nat.mul_le_mul_right target hPow
    omega

/-- If `(value + 1) * 2^c ≤ (least + 1) * 3^c` and `c ≤ total`, then the same holds with `total`. -/
theorem lift_growth_count {value least c total : Nat}
    (hLe : c ≤ total)
    (hBound : (value + 1) * 2 ^ c ≤ (least + 1) * 3 ^ c) :
    (value + 1) * 2 ^ total ≤ (least + 1) * 3 ^ total := by
  obtain ⟨extra, hExtra⟩ := Nat.exists_eq_add_of_le hLe
  subst hExtra
  rw [Nat.pow_add, Nat.pow_add]
  calc (value + 1) * (2 ^ c * 2 ^ extra)
      = ((value + 1) * 2 ^ c) * 2 ^ extra := by rw [Nat.mul_assoc]
    _ ≤ ((least + 1) * 3 ^ c) * 2 ^ extra := Nat.mul_le_mul_right _ hBound
    _ = (least + 1) * (3 ^ c * 2 ^ extra) := by rw [Nat.mul_assoc]
    _ ≤ (least + 1) * (3 ^ c * 3 ^ extra) := by
        apply Nat.mul_le_mul_left
        apply Nat.mul_le_mul_left
        exact Nat.pow_le_pow_left (by decide) extra
    _ = (least + 1) * (3 ^ c * 3 ^ extra) := rfl

/-- A forward step transfers a growth bound from the source to the target. -/
theorem growth_transfer {valuation source target least c : Nat}
    (hStep : 3 * source + 1 = 2 ^ valuation * target)
    (hVal : 1 ≤ valuation)
    (hSource : (source + 1) * 2 ^ c ≤ (least + 1) * 3 ^ c) :
    (target + 1) * 2 ^ (c + (if valuation = 1 then 1 else 0)) ≤
      (least + 1) * 3 ^ (c + (if valuation = 1 then 1 else 0)) := by
  rcases forward_step_plus_one hStep hVal with ⟨hOne, hEq⟩ | ⟨hTwo, hLe⟩
  · subst hOne
    simp
    rw [Nat.pow_succ, Nat.pow_succ]
    calc (target + 1) * (2 ^ c * 2)
        = (2 * (target + 1)) * 2 ^ c := by
          simp [Nat.mul_assoc, Nat.mul_comm]
      _ = (3 * (source + 1)) * 2 ^ c := by rw [hEq]
      _ = 3 * ((source + 1) * 2 ^ c) := by rw [Nat.mul_assoc]
      _ ≤ 3 * ((least + 1) * 3 ^ c) := Nat.mul_le_mul_left 3 hSource
      _ = (least + 1) * (3 ^ c * 3) := by
          simp [Nat.mul_comm, Nat.mul_left_comm]
  · have hNot : ¬ valuation = 1 := by omega
    simp [hNot]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hSource

theorem oneHalvingCount_cons (valuation : Nat) (rest : List Nat) :
    oneHalvingCount (valuation :: rest) =
      (if valuation = 1 then 1 else 0) + oneHalvingCount rest := rfl

/-- If `least` occurs in a chain, then the head of the chain, which is reached from `least`
by forward steps, satisfies the growth bound with the one-halving count of the chain. -/
theorem chain_head_growth_of_least_mem : ∀ {nodes valuations : List Nat},
    OddStepChain nodes valuations →
    (∀ valuation ∈ valuations, 1 ≤ valuation) →
    ∀ least, least ∈ nodes →
    ∀ head, nodes.head? = some head →
    (head + 1) * 2 ^ oneHalvingCount valuations ≤
      (least + 1) * 3 ^ oneHalvingCount valuations := by
  intro nodes valuations hChain
  induction hChain with
  | single node =>
    intro _ least hMem head hHead
    simp at hMem hHead
    subst hMem
    subst hHead
    simp [oneHalvingCount]
  | @step source target nodes0 valuations0 valuation hStep hRest ih =>
    intro hVal least hMem head hHead
    simp at hHead
    subst hHead
    have hValHead : 1 ≤ valuation := hVal valuation (by simp)
    have hValRest : ∀ v ∈ valuations0, 1 ≤ v := by
      intro v hv
      exact hVal v (List.mem_cons_of_mem _ hv)
    simp only [List.mem_cons] at hMem
    rcases hMem with hLeastTarget | hLeastRest
    · subst hLeastTarget
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    · have hSourceHead : (source :: nodes0).head? = some source := rfl
      have hSourceBound := ih hValRest least (by simpa using hLeastRest) source hSourceHead
      have hTransfer := growth_transfer (least := least) (c := oneHalvingCount valuations0) hStep hValHead hSourceBound
      rw [oneHalvingCount_cons]
      have hComm : (if valuation = 1 then 1 else 0) + oneHalvingCount valuations0 =
          oneHalvingCount valuations0 + (if valuation = 1 then 1 else 0) := Nat.add_comm _ _
      rw [hComm]
      exact hTransfer

/-- The tail of a chain with at least one step is a chain. -/
theorem chain_tail : ∀ {nodes valuations : List Nat},
    OddStepChain nodes valuations →
    nodes.tail ≠ [] →
    ∃ tailVals, OddStepChain nodes.tail tailVals ∧
      oneHalvingCount tailVals ≤ oneHalvingCount valuations ∧
      valuations = (match valuations with | [] => [] | v :: _ => v :: tailVals) := by
  intro nodes valuations hChain
  cases hChain with
  | single node =>
    intro hNe
    simp at hNe
  | @step source target nodes0 valuations0 valuation hStep hRest =>
    intro _
    refine ⟨valuations0, hRest, ?_, rfl⟩
    rw [oneHalvingCount_cons]
    omega

/-- Every node of a chain is the head of a suffix chain, and that suffix is a chain. -/
theorem chain_suffix_of_mem : ∀ {nodes valuations : List Nat},
    OddStepChain nodes valuations →
    ∀ node ∈ nodes,
    ∃ suffix suffixVals,
      suffix.head? = some node ∧
      (∀ x ∈ suffix, x ∈ nodes) ∧
      OddStepChain suffix suffixVals ∧
      oneHalvingCount suffixVals ≤ oneHalvingCount valuations ∧
      (∀ v ∈ suffixVals, v ∈ valuations) := by
  intro nodes valuations hChain
  induction hChain with
  | single node0 =>
    intro node hMem
    simp at hMem
    subst hMem
    exact ⟨[node], [], rfl, by simp, OddStepChain.single node, by simp [oneHalvingCount], by simp⟩
  | @step source target nodes0 valuations0 valuation hStep hRest ih =>
    intro node hMem
    simp only [List.mem_cons] at hMem
    rcases hMem with hHead | hTail
    · subst hHead
      refine ⟨node :: source :: nodes0, valuation :: valuations0, rfl, by simp, ?_, Nat.le_refl _, by simp⟩
      exact OddStepChain.step valuation hStep hRest
    · obtain ⟨suffix, suffixVals, hSuffixHead, hSuffixMem, hSuffixChain, hCount, hVals⟩ :=
        ih node (by simpa using hTail)
      refine ⟨suffix, suffixVals, hSuffixHead, ?_, hSuffixChain, ?_, ?_⟩
      · intro x hx
        exact List.mem_cons_of_mem _ (hSuffixMem x hx)
      · rw [oneHalvingCount_cons]
        omega
      · intro v hv
        exact List.mem_cons_of_mem _ (hVals v hv)

/-- Combining two growth bounds whose counts add up to at most `total`. -/
theorem combine_growth {node middle least a b total : Nat}
    (hSum : a + b ≤ total)
    (hMiddle : (middle + 1) * 2 ^ a ≤ (least + 1) * 3 ^ a)
    (hNode : (node + 1) * 2 ^ b ≤ (middle + 1) * 3 ^ b) :
    (node + 1) * 2 ^ total ≤ (least + 1) * 3 ^ total := by
  have hComb : (node + 1) * 2 ^ (a + b) ≤ (least + 1) * 3 ^ (a + b) := by
    rw [Nat.pow_add, Nat.pow_add]
    calc (node + 1) * (2 ^ a * 2 ^ b)
        = ((node + 1) * 2 ^ b) * 2 ^ a := by
          simp [Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ ((middle + 1) * 3 ^ b) * 2 ^ a := Nat.mul_le_mul_right _ hNode
      _ = ((middle + 1) * 2 ^ a) * 3 ^ b := by
          simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ ((least + 1) * 3 ^ a) * 3 ^ b := Nat.mul_le_mul_right _ hMiddle
      _ = (least + 1) * (3 ^ a * 3 ^ b) := by rw [Nat.mul_assoc]
  exact lift_growth_count hSum hComb

/-- The suffix of a chain starting at a member ends where the chain ends. -/
theorem chain_suffix_last : ∀ {nodes valuations : List Nat},
    OddStepChain nodes valuations →
    ∀ node ∈ nodes,
    ∃ suffix suffixVals,
      suffix.head? = some node ∧
      suffix.getLast? = nodes.getLast? ∧
      OddStepChain suffix suffixVals ∧
      oneHalvingCount suffixVals ≤ oneHalvingCount valuations ∧
      (∀ v ∈ suffixVals, 1 ≤ v → True) := by
  intro nodes valuations hChain
  induction hChain with
  | single node0 =>
    intro node hMem
    simp at hMem
    subst hMem
    exact ⟨[node], [], rfl, rfl, OddStepChain.single node, by simp [oneHalvingCount], fun _ _ _ => trivial⟩
  | @step source target nodes0 valuations0 valuation hStep hRest ih =>
    intro node hMem
    simp only [List.mem_cons] at hMem
    rcases hMem with hHead | hTail
    · subst hHead
      refine ⟨node :: source :: nodes0, valuation :: valuations0, rfl, rfl, ?_, Nat.le_refl _, fun _ _ _ => trivial⟩
      exact OddStepChain.step valuation hStep hRest
    · obtain ⟨suffix, suffixVals, hSuffixHead, hSuffixLast, hSuffixChain, hCount, _⟩ :=
        ih node (by simpa using hTail)
      refine ⟨suffix, suffixVals, hSuffixHead, ?_, hSuffixChain, ?_, fun _ _ _ => trivial⟩
      · rw [hSuffixLast]
        -- last of rest equals last of full
        have hRestNe : source :: nodes0 ≠ [] := by simp
        cases hRestList : source :: nodes0 with
        | nil => exact absurd hRestList hRestNe
        | cons head tail =>
          simp
      · rw [oneHalvingCount_cons]
        omega

/-- A suffix chain whose valuations form a suffix of the whole valuation list. -/
theorem chain_suffix_vals : ∀ {nodes valuations : List Nat},
    OddStepChain nodes valuations →
    ∀ node ∈ nodes,
    ∃ suffix suffixVals,
      suffix.head? = some node ∧
      suffix.getLast? = nodes.getLast? ∧
      OddStepChain suffix suffixVals ∧
      (∃ beforeNodes, nodes = beforeNodes ++ suffix) ∧
      ∃ beforeVals, valuations = beforeVals ++ suffixVals := by
  intro nodes valuations hChain
  induction hChain with
  | single node0 =>
    intro node hMem
    simp at hMem
    subst hMem
    exact ⟨[node], [], rfl, rfl, OddStepChain.single node, ⟨[], rfl⟩, [], rfl⟩
  | @step source target nodes0 valuations0 valuation hStep hRest ih =>
    intro node hMem
    simp only [List.mem_cons] at hMem
    rcases hMem with hHead | hTail
    · subst hHead
      exact ⟨node :: source :: nodes0, valuation :: valuations0, rfl, rfl,
        OddStepChain.step valuation hStep hRest, ⟨[], rfl⟩, [], rfl⟩
    · obtain ⟨suffix, suffixVals, hSuffixHead, hSuffixLast, hSuffixChain, ⟨beforeNodes, hBeforeNodes⟩, beforeVals, hBefore⟩ :=
        ih node (by simpa using hTail)
      refine ⟨suffix, suffixVals, hSuffixHead, ?_, hSuffixChain, ⟨target :: beforeNodes, by rw [hBeforeNodes]; rfl⟩, valuation :: beforeVals, ?_⟩
      · rw [hSuffixLast]
        have hRestNe : source :: nodes0 ≠ [] := by simp
        cases hRestList : source :: nodes0 with
        | nil => exact absurd hRestList hRestNe
        | cons head tail => simp
      · simp [hBefore]

theorem oneHalvingCount_suffix_le (beforeVals suffixVals : List Nat) :
    oneHalvingCount suffixVals ≤ oneHalvingCount (beforeVals ++ suffixVals) := by
  rw [oneHalvingCount_append]
  omega

theorem mem_of_getLast? : ∀ {xs : List Nat} {x : Nat}, xs.getLast? = some x → x ∈ xs := by
  intro xs
  induction xs with
  | nil =>
    intro x h
    simp at h
  | cons head tail ih =>
    intro x h
    cases tail with
    | nil =>
      simp at h
      subst h
      simp
    | cons next more =>
      have hTail : (next :: more).getLast? = some x := by
        simpa using h
      exact List.mem_cons_of_mem _ (ih hTail)

/-- If the last node of a chain is bounded relative to `base` with count `c`, then every node
is bounded relative to `base` with count `c` plus the one-halving steps of the chain. -/
theorem chain_growth_from_last : ∀ {nodes valuations : List Nat},
    OddStepChain nodes valuations →
    (∀ v ∈ valuations, 1 ≤ v) →
    ∀ (base c last : Nat),
      nodes.getLast? = some last →
      (last + 1) * 2 ^ c ≤ (base + 1) * 3 ^ c →
      ∀ node ∈ nodes,
        (node + 1) * 2 ^ (c + oneHalvingCount valuations) ≤
          (base + 1) * 3 ^ (c + oneHalvingCount valuations) := by
  intro nodes valuations hChain
  induction hChain with
  | single node0 =>
    intro _ base c last hLast hBound node hMem
    simp at hLast hMem
    subst hLast
    subst hMem
    simpa [oneHalvingCount] using hBound
  | @step source target nodes0 valuations0 valuation hStep hRest ih =>
    intro hVal base c last hLast hBound node hMem
    have hValHead : 1 ≤ valuation := hVal valuation (by simp)
    have hValRest : ∀ v ∈ valuations0, 1 ≤ v := fun v hv => hVal v (List.mem_cons_of_mem _ hv)
    have hLastRest : (source :: nodes0).getLast? = some last := by
      simpa using hLast
    simp only [List.mem_cons] at hMem
    rcases hMem with hHead | hTail
    · subst hHead
      -- the head is the forward image of source, and source is bounded from last
      have hSourceMem : source ∈ source :: nodes0 := by simp
      have hSourceBound := ih hValRest base c last hLastRest hBound source hSourceMem
      have hTransfer := growth_transfer (least := base)
        (c := c + oneHalvingCount valuations0) hStep hValHead hSourceBound
      rw [oneHalvingCount_cons]
      have hAssoc : c + ((if valuation = 1 then 1 else 0) + oneHalvingCount valuations0) =
          (c + oneHalvingCount valuations0) + (if valuation = 1 then 1 else 0) := by omega
      rw [hAssoc]
      exact hTransfer
    · have hNodeBound := ih hValRest base c last hLastRest hBound node (by simpa using hTail)
      apply lift_growth_count ?_ hNodeBound
      rw [oneHalvingCount_cons]
      omega

/-- If `least` occurs in a chain, the head is bounded relative to `least` using only the
one-halving steps between the head and `least`. The count is returned explicitly. -/
theorem chain_head_growth_prefix : ∀ {nodes valuations : List Nat},
    OddStepChain nodes valuations →
    (∀ valuation ∈ valuations, 1 ≤ valuation) →
    ∀ least, least ∈ nodes →
    ∀ head, nodes.head? = some head →
    ∃ c, c ≤ oneHalvingCount valuations ∧
      (head + 1) * 2 ^ c ≤ (least + 1) * 3 ^ c := by
  intro nodes valuations hChain
  induction hChain with
  | single node =>
    intro _ least hMem head hHead
    simp at hMem hHead
    subst hMem
    subst hHead
    exact ⟨0, by simp [oneHalvingCount], by simp⟩
  | @step source target nodes0 valuations0 valuation hStep hRest ih =>
    intro hVal least hMem head hHead
    simp at hHead
    subst hHead
    have hValHead : 1 ≤ valuation := hVal valuation (by simp)
    have hValRest : ∀ v ∈ valuations0, 1 ≤ v := fun v hv => hVal v (List.mem_cons_of_mem _ hv)
    simp only [List.mem_cons] at hMem
    rcases hMem with hLeastTarget | hLeastRest
    · subst hLeastTarget
      exact ⟨0, Nat.zero_le _, by simp⟩
    · obtain ⟨c, hCLe, hBound⟩ := ih hValRest least (by simpa using hLeastRest) source rfl
      refine ⟨c + (if valuation = 1 then 1 else 0), ?_, ?_⟩
      · rw [oneHalvingCount_cons]
        omega
      · exact growth_transfer hStep hValHead hBound

/-- Propagation from the last node, with the count of the suffix starting at the node. -/
theorem chain_growth_from_last_suffix : ∀ {nodes valuations : List Nat},
    OddStepChain nodes valuations →
    (∀ v ∈ valuations, 1 ≤ v) →
    ∀ (base c last : Nat),
      nodes.getLast? = some last →
      (last + 1) * 2 ^ c ≤ (base + 1) * 3 ^ c →
      ∀ node ∈ nodes,
        ∃ d, d ≤ oneHalvingCount valuations ∧
          (node + 1) * 2 ^ (c + d) ≤ (base + 1) * 3 ^ (c + d) := by
  intro nodes valuations hChain
  induction hChain with
  | single node0 =>
    intro _ base c last hLast hBound node hMem
    simp at hLast hMem
    subst hLast
    subst hMem
    exact ⟨0, Nat.zero_le _, by simpa [oneHalvingCount] using hBound⟩
  | @step source target nodes0 valuations0 valuation hStep hRest ih =>
    intro hVal base c last hLast hBound node hMem
    have hValHead : 1 ≤ valuation := hVal valuation (by simp)
    have hValRest : ∀ v ∈ valuations0, 1 ≤ v := fun v hv => hVal v (List.mem_cons_of_mem _ hv)
    have hLastRest : (source :: nodes0).getLast? = some last := by simpa using hLast
    simp only [List.mem_cons] at hMem
    rcases hMem with hHead | hTail
    · subst hHead
      have hSourceMem : source ∈ source :: nodes0 := by simp
      obtain ⟨d, hDLe, hSourceBound⟩ := ih hValRest base c last hLastRest hBound source hSourceMem
      refine ⟨d + (if valuation = 1 then 1 else 0), ?_, ?_⟩
      · rw [oneHalvingCount_cons]
        omega
      · have hTransfer := growth_transfer (least := base) (c := c + d) hStep hValHead hSourceBound
        have hAssoc : c + (d + (if valuation = 1 then 1 else 0)) =
            (c + d) + (if valuation = 1 then 1 else 0) := by omega
        rw [hAssoc]
        exact hTransfer
    · obtain ⟨d, hDLe, hNodeBound⟩ := ih hValRest base c last hLastRest hBound node (by simpa using hTail)
      refine ⟨d, ?_, hNodeBound⟩
      rw [oneHalvingCount_cons]
      omega

theorem chain_length : ∀ {nodes valuations : List Nat},
    OddStepChain nodes valuations → nodes.length = valuations.length + 1 := by
  intro nodes valuations hChain
  induction hChain with
  | single node => rfl
  | step valuation hStep hRest ih =>
    simp [ih]

/-- A suffix of a list that ends at the same last element and has the same length is the list itself. -/
theorem suffix_eq_of_length_eq : ∀ (nodes suffix : List Nat),
    (∃ before, nodes = before ++ suffix) →
    suffix.length = nodes.length →
    suffix = nodes := by
  intro nodes suffix hSuffix hLen
  obtain ⟨before, hBefore⟩ := hSuffix
  have hBeforeNil : before = [] := by
    have hLen' : before.length + suffix.length = nodes.length := by
      rw [hBefore, List.length_append]
    have : before.length = 0 := by omega
    exact List.eq_nil_of_length_eq_zero this
  subst hBeforeNil
  simpa using hBefore.symm

/-- If `least` lies before a suffix of the chain, the head is bounded relative to `least`
with a count at most the one-halving count of the valuations before that suffix. -/
theorem chain_head_growth_prefix_before : ∀ {nodes valuations : List Nat},
    OddStepChain nodes valuations →
    (∀ valuation ∈ valuations, 1 ≤ valuation) →
    ∀ least, least ∈ nodes →
    ∀ head, nodes.head? = some head →
    ∀ (beforeVals suffixVals : List Nat) (suffix : List Nat),
      valuations = beforeVals ++ suffixVals →
      OddStepChain suffix suffixVals →
      (∃ beforeNodes, nodes = beforeNodes ++ suffix) →
      least ∉ suffix →
      ∃ c, c ≤ oneHalvingCount beforeVals ∧
        (head + 1) * 2 ^ c ≤ (least + 1) * 3 ^ c := by
  intro nodes valuations hChain
  induction hChain with
  | single node =>
    intro _ least hMem head hHead beforeVals suffixVals suffix hSplit hSuffix hSuffixNodes hNot
    simp at hMem hHead
    subst hMem
    subst hHead
    have hLenSuffix := chain_length hSuffix
    have hLenNodes : ([least] : List Nat).length = 1 := rfl
    -- suffix length ≤ 1 and suffix is a suffix containing? 
    have hSuffixLen : suffix.length ≤ 1 := by
      obtain ⟨beforeNodes, hBeforeNodes⟩ := hSuffixNodes
      have := congrArg List.length hBeforeNodes
      simp at this
      omega
    have hSuffixNe : suffix ≠ [] := by
      intro hNil
      subst hNil
      cases hSuffix
    have hNodeSuffix : least ∈ suffix := by
      obtain ⟨beforeNodes, hBeforeNodes⟩ := hSuffixNodes
      have hLen : suffix.length = 1 := by
        have hPos : 1 ≤ suffix.length := by
          cases suffix with
          | nil => exact absurd rfl hSuffixNe
          | cons _ _ => simp
        omega
      have hEq := suffix_eq_of_length_eq [least] suffix ⟨beforeNodes, hBeforeNodes⟩ (by omega)
      rw [hEq]
      simp
    exact absurd hNodeSuffix hNot
  | @step source target nodes0 valuations0 valuation hStep hRest ih =>
    intro hVal least hMem head hHead beforeVals suffixVals suffix hSplit hSuffix hSuffixNodes hNot
    simp at hHead
    subst hHead
    have hValHead : 1 ≤ valuation := hVal valuation (by simp)
    have hValRest : ∀ v ∈ valuations0, 1 ≤ v := fun v hv => hVal v (List.mem_cons_of_mem _ hv)
    simp only [List.mem_cons] at hMem
    rcases hMem with hLeastTarget | hLeastRest
    · subst hLeastTarget
      exact ⟨0, Nat.zero_le _, by simp⟩
    · cases beforeVals with
      | nil =>
        simp at hSplit
        subst hSplit
        have hLenSuffix := chain_length hSuffix
        have hLenNodes := chain_length (OddStepChain.step valuation hStep hRest)
        have hEq : suffix = target :: source :: nodes0 := by
          apply suffix_eq_of_length_eq
          · exact hSuffixNodes
          · omega
        have hLeastSuffix : least ∈ suffix := by
          rw [hEq]
          exact List.mem_cons_of_mem _ (by simpa using hLeastRest)
        exact absurd hLeastSuffix hNot
      | cons v vs =>
        simp at hSplit
        obtain ⟨hv, hRestSplit⟩ := hSplit
        subst hv
        obtain ⟨beforeNodes, hBeforeNodes⟩ := hSuffixNodes
        have hRestSuffix : ∃ beforeRest, source :: nodes0 = beforeRest ++ suffix := by
          cases beforeNodes with
          | nil =>
            simp at hBeforeNodes
            -- suffix is the whole list, so least in suffix
            exfalso
            apply hNot
            rw [← hBeforeNodes]
            exact List.mem_cons_of_mem _ (by simpa using hLeastRest)
          | cons b bs =>
            simp at hBeforeNodes
            exact ⟨bs, hBeforeNodes.2⟩
        obtain ⟨c, hCLe, hBound⟩ :=
          ih hValRest least (by simpa using hLeastRest) source rfl vs suffixVals suffix
            hRestSplit hSuffix hRestSuffix hNot
        refine ⟨c + (if valuation = 1 then 1 else 0), ?_, ?_⟩
        · rw [oneHalvingCount_cons]
          omega
        · exact growth_transfer hStep hValHead hBound

/-- **Growth bound in a closed return.** Every node is bounded relative to the least node. -/
theorem closed_return_growth {nodes valuations : List Nat} {leastOdd node : Nat}
    (hClosed : ClosedOddReturn nodes valuations)
    (hVal : ∀ valuation ∈ valuations, 1 ≤ valuation)
    (hLeastMem : leastOdd ∈ nodes)
    (hNode : node ∈ nodes) :
    (node + 1) * 2 ^ oneHalvingCount valuations ≤
      (leastOdd + 1) * 3 ^ oneHalvingCount valuations := by
  obtain ⟨first, rest, hNodes, hChain⟩ := hClosed
  obtain ⟨suffix, suffixVals, hSuffixHead, hSuffixLast, hSuffixChain, hSuffixNodes, beforeVals, hBefore⟩ :=
    chain_suffix_vals hChain node hNode
  have hSuffixVal : ∀ v ∈ suffixVals, 1 ≤ v := by
    intro v hv
    apply hVal
    rw [hBefore]
    exact List.mem_append_right _ hv
  by_cases hLeastSuffix : leastOdd ∈ suffix
  · have hBound := chain_head_growth_of_least_mem hSuffixChain hSuffixVal leastOdd hLeastSuffix node hSuffixHead
    have hCount : oneHalvingCount suffixVals ≤ oneHalvingCount valuations := by
      rw [hBefore]
      exact oneHalvingCount_suffix_le _ _
    exact lift_growth_count hCount hBound
  · obtain ⟨c, hCLe, hHeadBound⟩ :=
      chain_head_growth_prefix_before hChain hVal leastOdd hLeastMem first (by rw [hNodes]; rfl)
        beforeVals suffixVals suffix hBefore hSuffixChain hSuffixNodes hLeastSuffix
    have hLastEq : nodes.getLast? = some first := by
      rw [hNodes]
      exact List.getLast?_concat
    have hSuffixEnds : suffix.getLast? = some first := by
      rw [hSuffixLast, hLastEq]
    have hFirstSuffix : first ∈ suffix := mem_of_getLast? hSuffixEnds
    obtain ⟨d, hDLe, hNodeBound⟩ :=
      chain_growth_from_last_suffix hSuffixChain hSuffixVal leastOdd c first hSuffixEnds hHeadBound
        node (by
          -- node is head of suffix
          obtain ⟨tailSuffix, hTailSuffix⟩ : ∃ tailSuffix, suffix = node :: tailSuffix := by
            cases suffix with
            | nil => simp at hSuffixHead
            | cons hd tl =>
              simp at hSuffixHead
              subst hSuffixHead
              exact ⟨tl, rfl⟩
          rw [hTailSuffix]
          simp)
    have hSum : c + d ≤ oneHalvingCount valuations := by
      have hDSuffix : d ≤ oneHalvingCount suffixVals := hDLe
      have hCountSum : oneHalvingCount beforeVals + oneHalvingCount suffixVals =
          oneHalvingCount valuations := by
        rw [hBefore, oneHalvingCount_append]
      omega
    exact lift_growth_count hSum hNodeBound

theorem oneHalvingCount_le_length (valuations : List Nat) :
    oneHalvingCount valuations ≤ valuations.length := by
  induction valuations with
  | nil => simp [oneHalvingCount]
  | cons valuation rest ih =>
    rw [oneHalvingCount_cons]
    simp
    split <;> omega

/-- The one-halving steps of the closed return are the red shoots from the seed to the node
before the bearer. -/
theorem closed_return_oneHalving_eq_red {init : LimbWord} {shoot : SegmentStep} :
    oneHalvingCount (forwardValuations init ++ [doublingCost shoot + 2]) =
      redShootCount init := by
  rw [oneHalvingCount_append, oneHalvingCount_forwardValuations]
  have : oneHalvingCount [doublingCost shoot + 2] = 0 := by
    have hCost : doublingCost shoot = 1 ∨ doublingCost shoot = 2 := by
      cases shoot <;> simp [doublingCost]
    simp [oneHalvingCount]
  rw [show oneHalvingCount [doublingCost shoot + 2] = 0 from by assumption]; omega

/-- From the growth bound and the published upper bound on the least node, every node is
bounded by the integer form of `(500 s^14.3 + 1) * (3/2)^(r+1)`. -/
theorem node_power_bound_of_growth {node leastOdd s c r : Nat}
    (hGrowth : (node + 1) * 2 ^ c ≤ (leastOdd + 1) * 3 ^ c)
    (hCount : c ≤ r + 1)
    (hLeast : leastOdd ^ 10 < 500 ^ 10 * s ^ 143)
    (hLeastPos : 1 ≤ leastOdd) :
    node ^ 10 * 2 ^ (10 * r) < 1500 ^ 10 * s ^ 143 * 3 ^ (10 * r) := by
  have hLift := lift_growth_count hCount hGrowth
  -- (node+1) * 2^(r+1) ≤ (leastOdd+1) * 3^(r+1)
  have hNode : node * 2 ^ r < leastOdd * 3 ^ (r + 1) := by
    have h1 : node * 2 ^ (r + 1) < (node + 1) * 2 ^ (r + 1) := by
      exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by decide))
    have h2 : (leastOdd + 1) * 3 ^ (r + 1) ≤ (2 * leastOdd) * 3 ^ (r + 1) := by
      apply Nat.mul_le_mul_right
      omega
    have h3 : node * 2 ^ (r + 1) < (2 * leastOdd) * 3 ^ (r + 1) := by
      exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h1 hLift) h2
    -- divide by 2
    have h4 : node * 2 ^ r * 2 < leastOdd * 3 ^ (r + 1) * 2 := by
      calc node * 2 ^ r * 2 = node * 2 ^ (r + 1) := by
            rw [Nat.pow_succ, Nat.mul_assoc]
        _ < (2 * leastOdd) * 3 ^ (r + 1) := h3
        _ = leastOdd * 3 ^ (r + 1) * 2 := by
            simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    exact Nat.lt_of_mul_lt_mul_right h4
  have hPow : (node * 2 ^ r) ^ 10 < (leastOdd * 3 ^ (r + 1)) ^ 10 :=
    Nat.pow_lt_pow_left hNode (by decide)
  have hLeft : (node * 2 ^ r) ^ 10 = node ^ 10 * 2 ^ (10 * r) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm r 10]
  have hRight : (leastOdd * 3 ^ (r + 1)) ^ 10 = leastOdd ^ 10 * 3 ^ (10 * (r + 1)) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (r + 1) 10]
  rw [hLeft, hRight] at hPow
  have hLeastPow : leastOdd ^ 10 * 3 ^ (10 * (r + 1)) <
      (500 ^ 10 * s ^ 143) * 3 ^ (10 * (r + 1)) :=
    Nat.mul_lt_mul_of_pos_right hLeast (Nat.pow_pos (by decide))
  have hChain := Nat.lt_trans hPow hLeastPow
  -- 500^10 * 3^(10(r+1)) = 500^10 * 3^10 * 3^(10 r) = 1500^10 * 3^(10 r)
  have hConst : 500 ^ 10 * 3 ^ (10 * (r + 1)) = 1500 ^ 10 * 3 ^ (10 * r) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
    have h1500 : (1500 : Nat) ^ 10 = 500 ^ 10 * 3 ^ 10 := by
      rw [← Nat.mul_pow]
    rw [h1500]
    simp [Nat.mul_assoc, Nat.mul_comm]
  have hEq : 500 ^ 10 * s ^ 143 * 3 ^ (10 * (r + 1)) =
      1500 ^ 10 * s ^ 143 * 3 ^ (10 * r) := by
    have h1 : 500 ^ 10 * s ^ 143 * 3 ^ (10 * (r + 1)) =
        (500 ^ 10 * 3 ^ (10 * (r + 1))) * s ^ 143 := by
      simp [Nat.mul_comm, Nat.mul_left_comm]
    rw [h1, hConst]
    simp [Nat.mul_comm, Nat.mul_left_comm]
  rw [← hEq]
  simpa [Nat.mul_assoc] using hChain



/-! ## From the node bound to the two size bounds -/

/-- Raising the node bound to the tenth power gives the hundredth-power form. -/
theorem node_hundredth_bound {node s r : Nat}
    (h : node ^ 10 * 2 ^ (10 * r) < 1500 ^ 10 * s ^ 143 * 3 ^ (10 * r)) :
    node ^ 100 * 2 ^ (100 * r) < 1500 ^ 100 * s ^ 1430 * 3 ^ (100 * r) := by
  have hPow := Nat.pow_lt_pow_left h (by decide : 10 ≠ 0)
  have hL : (node ^ 10 * 2 ^ (10 * r)) ^ 10 = node ^ 100 * 2 ^ (100 * r) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, show 10 * r * 10 = 100 * r by omega]
  have hR : (1500 ^ 10 * s ^ 143 * 3 ^ (10 * r)) ^ 10 =
      1500 ^ 100 * s ^ 1430 * 3 ^ (100 * r) := by
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul,
      show 10 * r * 10 = 100 * r by omega]
  rw [hL, hR] at hPow
  exact hPow

/-- Raising the node bound to the hundredth power gives the thousandth-power form. -/
theorem node_thousandth_bound {node s r : Nat}
    (h : node ^ 10 * 2 ^ (10 * r) < 1500 ^ 10 * s ^ 143 * 3 ^ (10 * r)) :
    node ^ 1000 * 2 ^ (1000 * r) < 1500 ^ 1000 * s ^ 14300 * 3 ^ (1000 * r) := by
  have hPow := Nat.pow_lt_pow_left h (by decide : 100 ≠ 0)
  have hL : (node ^ 10 * 2 ^ (10 * r)) ^ 100 = node ^ 1000 * 2 ^ (1000 * r) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, show 10 * r * 100 = 1000 * r by omega]
  have hR : (1500 ^ 10 * s ^ 143 * 3 ^ (10 * r)) ^ 100 =
      1500 ^ 1000 * s ^ 14300 * 3 ^ (1000 * r) := by
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul,
      show 10 * r * 100 = 1000 * r by omega]
  rw [hL, hR] at hPow
  exact hPow

/-- **Strong first size comparison.** For `t ≥ 100000001`,
`1500^400 * t^5720 * (3^63)^t < (2^100)^t`. -/
theorem strong_first_size_comparison {t : Nat} (ht : 100000001 ≤ t) :
    1500 ^ 400 * t ^ 5720 * (3 ^ 63) ^ t < (2 ^ 100) ^ t := by
  have hPoly := power_beats_polynomial_from (1500 ^ 400) 5720 1500000
    (by decide) (step_condition_of_large 5720 1500000 (by decide))
  obtain ⟨q, hq⟩ : ∃ q, t / 100 = q := ⟨_, rfl⟩
  have hqLarge : 1000000 ≤ q := by
    rw [← hq]
    exact (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  have hM := hPoly (10 * q) (by omega)
  have htBound : t ≤ 10 * (10 * q) + 99 := by
    have := Nat.div_add_mod t 100
    have hmod : t % 100 < 100 := Nat.mod_lt t (by decide)
    omega
  have hSmall : t ^ 5720 ≤ (10 * (10 * q) + 99) ^ 5720 := Nat.pow_le_pow_left htBound _
  have hA : 1500 ^ 400 * t ^ 5720 < 2 ^ (10 * q) := by
    calc 1500 ^ 400 * t ^ 5720 ≤ 1500 ^ 400 * (10 * (10 * q) + 99) ^ 5720 :=
          Nat.mul_le_mul_left _ hSmall
      _ < 2 ^ (10 * q) := hM
  have hGain := gain_pow_div_mul_pow_le (2 ^ 10) (2 ^ 100) (3 ^ 63) 100 t (by decide)
    block_first (by decide)
  have hDiv : 10 * q ≤ 10 * (t / 100) := by omega
  have hTwo : 2 ^ (10 * q) ≤ (2 ^ 10) ^ (t / 100) := by
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) hDiv
  calc 1500 ^ 400 * t ^ 5720 * (3 ^ 63) ^ t
      < 2 ^ (10 * q) * (3 ^ 63) ^ t := Nat.mul_lt_mul_of_pos_right hA (Nat.pow_pos (by decide))
    _ ≤ (2 ^ 10) ^ (t / 100) * (3 ^ 63) ^ t := Nat.mul_le_mul_right _ hTwo
    _ ≤ (2 ^ 100) ^ t := hGain

/-- **Strong second size comparison.** For `t ≥ 100000001`,
`1500^4000 * t^57200 * (3^1000)^t < (2^1586)^t`. -/
theorem strong_second_size_comparison {t : Nat} (ht : 100000001 ≤ t) :
    1500 ^ 4000 * t ^ 57200 * (3 ^ 1000) ^ t < (2 ^ 1586) ^ t := by
  have hPoly := power_beats_polynomial_from (1500 ^ 4000) 57200 10000000
    (by decide) (step_condition_of_large 57200 10000000 (by decide))
  obtain ⟨q, hq⟩ : ∃ q, t / 10 = q := ⟨_, rfl⟩
  have hqLarge : 10000000 ≤ q := by
    rw [← hq]
    exact (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  have hM := hPoly q (by omega)
  have htBound : t ≤ 10 * q + 99 := by
    have := Nat.div_add_mod t 10
    have hmod : t % 10 < 10 := Nat.mod_lt t (by decide)
    omega
  have hSmall : t ^ 57200 ≤ (10 * q + 99) ^ 57200 := Nat.pow_le_pow_left htBound _
  have hA : 1500 ^ 4000 * t ^ 57200 < 2 ^ q := by
    calc 1500 ^ 4000 * t ^ 57200 ≤ 1500 ^ 4000 * (10 * q + 99) ^ 57200 :=
          Nat.mul_le_mul_left _ hSmall
      _ < 2 ^ q := hM
  have hGain := gain_pow_div_mul_pow_le (2 ^ 10) (2 ^ 1586) (3 ^ 1000) 10 t (by decide)
    block_second (by decide)
  have hDiv : q ≤ 10 * (t / 10) := by omega
  have hTwo : 2 ^ q ≤ (2 ^ 10) ^ (t / 10) := by
    have h3 : (2 ^ 10) ^ (t / 10) = 2 ^ (10 * (t / 10)) := by rw [← Nat.pow_mul]
    rw [h3]
    exact Nat.pow_le_pow_right (by decide) hDiv
  calc 1500 ^ 4000 * t ^ 57200 * (3 ^ 1000) ^ t
      < 2 ^ q * (3 ^ 1000) ^ t := Nat.mul_lt_mul_of_pos_right hA (Nat.pow_pos (by decide))
    _ ≤ (2 ^ 10) ^ (t / 10) * (3 ^ 1000) ^ t := Nat.mul_le_mul_right _ hTwo
    _ ≤ (2 ^ 1586) ^ t := hGain

/-! ## Slack for the slightly weaker quarter bound `s ≤ 4 r + 3` -/

/-- If `2 * n * d ≤ x`, then `(x + d)^n ≤ 2 * x^n`. -/
theorem add_pow_le_two_mul_pow {n x d : Nat} (h : 2 * (n * d) ≤ x) :
    (x + d) ^ n ≤ 2 * x ^ n := by
  have hnd : n * d ≤ x := by omega
  have hBound := add_pow_mul_sub_le n x d hnd
  have hHalf : x ≤ 2 * (x - n * d) := by omega
  by_cases hx : x = 0
  · subst hx
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; simp
    · have hnd0 : n * d = 0 := by omega
      rcases Nat.mul_eq_zero.mp hnd0 with h | h
      · omega
      · subst h; rw [Nat.zero_pow hpos]; simp
  · have hMul : (x + d) ^ n * x ≤ (2 * x ^ n) * x := by
      calc (x + d) ^ n * x ≤ (x + d) ^ n * (2 * (x - n * d)) := Nat.mul_le_mul_left _ hHalf
        _ = 2 * ((x + d) ^ n * (x - n * d)) := by
            simp [Nat.mul_assoc, Nat.mul_comm]
        _ ≤ 2 * x ^ (n + 1) := Nat.mul_le_mul_left _ hBound
        _ = (2 * x ^ n) * x := by
            rw [Nat.pow_succ]; simp [Nat.mul_assoc, Nat.mul_comm]
    exact Nat.le_of_mul_le_mul_right hMul (by omega)

/-- One step multiplies `(10 m + 99)^degree` by at most `4/3`, once `m` is large. -/
theorem polynomial_step_growth {degree m : Nat} (hm : 40 * degree + 99 ≤ 10 * m) :
    3 * (10 * m + 109) ^ degree ≤ 4 * (10 * m + 99) ^ degree := by
  have hd : degree * 10 ≤ 10 * m + 99 := by omega
  have hBound := add_pow_mul_sub_le degree (10 * m + 99) 10 hd
  have hx : 10 * m + 99 + 10 = 10 * m + 109 := by omega
  rw [hx, Nat.pow_succ] at hBound
  have hRatio : 3 * (10 * m + 99) ≤ 4 * ((10 * m + 99) - degree * 10) := by omega
  have hPos : 0 < (10 * m + 99) - degree * 10 := by omega
  have hMul : (3 * (10 * m + 109) ^ degree) * ((10 * m + 99) - degree * 10) ≤
      (4 * (10 * m + 99) ^ degree) * ((10 * m + 99) - degree * 10) := by
    calc (3 * (10 * m + 109) ^ degree) * ((10 * m + 99) - degree * 10)
        = 3 * ((10 * m + 109) ^ degree * ((10 * m + 99) - degree * 10)) := by
          simp [Nat.mul_assoc]
      _ ≤ 3 * ((10 * m + 99) ^ degree * (10 * m + 99)) := Nat.mul_le_mul_left _ hBound
      _ = (10 * m + 99) ^ degree * (3 * (10 * m + 99)) := by
          ac_rfl
      _ ≤ (10 * m + 99) ^ degree * (4 * ((10 * m + 99) - degree * 10)) :=
          Nat.mul_le_mul_left _ hRatio
      _ = (4 * (10 * m + 99) ^ degree) * ((10 * m + 99) - degree * 10) := by
          ac_rfl
  exact Nat.le_of_mul_le_mul_right hMul hPos

/-- After `k` steps the polynomial grows by at most `(4/3)^k`. -/
theorem polynomial_growth_steps (degree : Nat) :
    ∀ (k m : Nat), 40 * degree + 99 ≤ 10 * m →
      3 ^ k * (10 * (m + k) + 99) ^ degree ≤ 4 ^ k * (10 * m + 99) ^ degree := by
  intro k
  induction k with
  | zero =>
    intro m _
    simp
  | succ k ih =>
    intro m hm
    have hPrev := ih m hm
    have hStep := polynomial_step_growth (degree := degree) (m := m + k) (by omega)
    have hNext : 10 * (m + k) + 109 = 10 * (m + (k + 1)) + 99 := by omega
    rw [hNext] at hStep
    calc 3 ^ (k + 1) * (10 * (m + (k + 1)) + 99) ^ degree
        = 3 ^ k * (3 * (10 * (m + (k + 1)) + 99) ^ degree) := by
          rw [Nat.pow_succ]; simp [Nat.mul_assoc]
      _ ≤ 3 ^ k * (4 * (10 * (m + k) + 99) ^ degree) := Nat.mul_le_mul_left _ hStep
      _ = 4 * (3 ^ k * (10 * (m + k) + 99) ^ degree) := by
          ac_rfl
      _ ≤ 4 * (4 ^ k * (10 * m + 99) ^ degree) := Nat.mul_le_mul_left _ hPrev
      _ = 4 ^ (k + 1) * (10 * m + 99) ^ degree := by
          rw [Nat.pow_succ]; simp [Nat.mul_assoc, Nat.mul_comm]

/-- `(3/2)^k ≤ (3/2)^j` for `k ≤ j`, in product form. -/
theorem three_two_pow_mono {k j : Nat} (hkj : k ≤ j) : 3 ^ k * 2 ^ j ≤ 2 ^ k * 3 ^ j := by
  obtain ⟨d, hd⟩ : ∃ d, j = k + d := ⟨j - k, by omega⟩
  subst hd
  rw [Nat.pow_add, Nat.pow_add]
  have h23 : 2 ^ d ≤ 3 ^ d := Nat.pow_le_pow_left (by decide) d
  calc 3 ^ k * (2 ^ k * 2 ^ d) = (3 ^ k * 2 ^ k) * 2 ^ d := by rw [Nat.mul_assoc]
    _ ≤ (3 ^ k * 2 ^ k) * 3 ^ d := Nat.mul_le_mul_left _ h23
    _ = 2 ^ k * (3 ^ k * 3 ^ d) := by simp [Nat.mul_assoc, Nat.mul_comm]

/-- **Slack.** If the endpoint holds at `start`, and `start + k ≤ m`, then the polynomial at `m`
is smaller than `2^m` by a factor `(3/2)^k`. -/
theorem power_beats_polynomial_with_slack (constant degree start k m : Nat)
    (hStart : constant * (10 * start + 99) ^ degree < 2 ^ start)
    (hLarge : 40 * degree + 99 ≤ 10 * start)
    (hm : start + k ≤ m) :
    3 ^ k * (constant * (10 * m + 99) ^ degree) < 2 ^ k * 2 ^ m := by
  obtain ⟨j, hj⟩ : ∃ j, m - start = j := ⟨_, rfl⟩
  have hkj : k ≤ j := by omega
  have hmEq : m = start + j := by omega
  subst hmEq
  have hGrowth := polynomial_growth_steps degree j start hLarge
  have hCore : constant * (10 * (start + j) + 99) ^ degree * 3 ^ j < 2 ^ (start + j) * 2 ^ j := by
    calc constant * (10 * (start + j) + 99) ^ degree * 3 ^ j
        = constant * (3 ^ j * (10 * (start + j) + 99) ^ degree) := by
          ac_rfl
      _ ≤ constant * (4 ^ j * (10 * start + 99) ^ degree) := Nat.mul_le_mul_left _ hGrowth
      _ = 4 ^ j * (constant * (10 * start + 99) ^ degree) := by
          ac_rfl
      _ < 4 ^ j * 2 ^ start := Nat.mul_lt_mul_of_pos_left hStart (Nat.pow_pos (by decide))
      _ = 2 ^ (start + j) * 2 ^ j := by
          rw [show (4 : Nat) ^ j = 2 ^ j * 2 ^ j by rw [show (4 : Nat) = 2 * 2 from rfl, Nat.mul_pow],
            Nat.pow_add]
          ac_rfl
  have hMono := three_two_pow_mono hkj
  have hMul : (constant * (10 * (start + j) + 99) ^ degree * 3 ^ j) * 3 ^ k <
      (2 ^ (start + j) * 2 ^ j) * 3 ^ k :=
    Nat.mul_lt_mul_of_pos_right hCore (Nat.pow_pos (by decide))
  have hLeft : (constant * (10 * (start + j) + 99) ^ degree * 3 ^ j) * 3 ^ k =
      3 ^ j * (3 ^ k * (constant * (10 * (start + j) + 99) ^ degree)) := by
    ac_rfl
  have hRight : (2 ^ (start + j) * 2 ^ j) * 3 ^ k = 2 ^ j * (3 ^ k * 2 ^ (start + j)) := by
    ac_rfl
  rw [hLeft, hRight] at hMul
  have hTarget : 3 ^ j * (3 ^ k * (constant * (10 * (start + j) + 99) ^ degree)) <
      3 ^ j * (2 ^ k * 2 ^ (start + j)) := by
    calc 3 ^ j * (3 ^ k * (constant * (10 * (start + j) + 99) ^ degree))
        < 2 ^ j * (3 ^ k * 2 ^ (start + j)) := hMul
      _ = (3 ^ k * 2 ^ j) * 2 ^ (start + j) := by
          ac_rfl
      _ ≤ (2 ^ k * 3 ^ j) * 2 ^ (start + j) := Nat.mul_le_mul_right _ hMono
      _ = 3 ^ j * (2 ^ k * 2 ^ (start + j)) := by
          ac_rfl
  exact Nat.lt_of_mul_lt_mul_left hTarget



/-- **Strong first size comparison with slack.** For `t ≥ 100000001`,
`2 * (1500^400 * t^5720 * (3^63)^t) < (2^100)^t`. -/
theorem strong_first_size_comparison_slack {t : Nat} (ht : 99999998 ≤ t) :
    2 * (1500 ^ 400 * t ^ 5720 * (3 ^ 63) ^ t) < (2 ^ 100) ^ t := by
  obtain ⟨q, hq⟩ : ∃ q, t / 100 = q := ⟨_, rfl⟩
  have hqLarge : 999999 ≤ q := by
    rw [← hq]
    exact (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  have hM := power_beats_polynomial_with_slack (1500 ^ 400) 5720 1500000 2 (10 * q)
    (by decide) (by decide) (by omega)
  have htBound : t ≤ 10 * (10 * q) + 99 := by
    have := Nat.div_add_mod t 100
    have hmod : t % 100 < 100 := Nat.mod_lt t (by decide)
    omega
  have hSmall : t ^ 5720 ≤ (10 * (10 * q) + 99) ^ 5720 := Nat.pow_le_pow_left htBound _
  have hNine : 9 * (1500 ^ 400 * t ^ 5720) < 4 * 2 ^ (10 * q) := by
    calc 9 * (1500 ^ 400 * t ^ 5720) ≤ 9 * (1500 ^ 400 * (10 * (10 * q) + 99) ^ 5720) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hSmall)
      _ = 3 ^ 2 * (1500 ^ 400 * (10 * (10 * q) + 99) ^ 5720) := by rfl
      _ < 2 ^ 2 * 2 ^ (10 * q) := hM
      _ = 4 * 2 ^ (10 * q) := by rfl
  have hA : 2 * (1500 ^ 400 * t ^ 5720) < 2 ^ (10 * q) := by omega
  have hGain := gain_pow_div_mul_pow_le (2 ^ 10) (2 ^ 100) (3 ^ 63) 100 t (by decide)
    block_first (by decide)
  have hDiv : 10 * q ≤ 10 * (t / 100) := by omega
  have hTwo : 2 ^ (10 * q) ≤ (2 ^ 10) ^ (t / 100) := by
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) hDiv
  calc 2 * (1500 ^ 400 * t ^ 5720 * (3 ^ 63) ^ t)
      = (2 * (1500 ^ 400 * t ^ 5720)) * (3 ^ 63) ^ t := by ac_rfl
    _ < 2 ^ (10 * q) * (3 ^ 63) ^ t := Nat.mul_lt_mul_of_pos_right hA (Nat.pow_pos (by decide))
    _ ≤ (2 ^ 10) ^ (t / 100) * (3 ^ 63) ^ t := Nat.mul_le_mul_right _ hTwo
    _ ≤ (2 ^ 100) ^ t := hGain

/-- **Strong second size comparison with slack.** For `t ≥ 100000001`,
`2 * (1500^4000 * t^57200 * (3^1000)^t) < (2^1586)^t`. -/
theorem strong_second_size_comparison_slack {t : Nat} (ht : 99999998 ≤ t) :
    2 * (1500 ^ 4000 * t ^ 57200 * (3 ^ 1000) ^ t) < (2 ^ 1586) ^ t := by
  obtain ⟨q, hq⟩ : ∃ q, t / 10 = q := ⟨_, rfl⟩
  have hqLarge : 9999999 ≤ q := by
    rw [← hq]
    exact (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  have hM := power_beats_polynomial_with_slack (1500 ^ 4000) 57200 9000000 2 q
    (by decide) (by decide) (by omega)
  have htBound : t ≤ 10 * q + 99 := by
    have := Nat.div_add_mod t 10
    have hmod : t % 10 < 10 := Nat.mod_lt t (by decide)
    omega
  have hSmall : t ^ 57200 ≤ (10 * q + 99) ^ 57200 := Nat.pow_le_pow_left htBound _
  have hNine : 9 * (1500 ^ 4000 * t ^ 57200) < 4 * 2 ^ q := by
    calc 9 * (1500 ^ 4000 * t ^ 57200) ≤ 9 * (1500 ^ 4000 * (10 * q + 99) ^ 57200) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hSmall)
      _ = 3 ^ 2 * (1500 ^ 4000 * (10 * q + 99) ^ 57200) := by rfl
      _ < 2 ^ 2 * 2 ^ q := hM
      _ = 4 * 2 ^ q := by rfl
  have hA : 2 * (1500 ^ 4000 * t ^ 57200) < 2 ^ q := by omega
  have hGain := gain_pow_div_mul_pow_le (2 ^ 10) (2 ^ 1586) (3 ^ 1000) 10 t (by decide)
    block_second (by decide)
  have hDiv : q ≤ 10 * (t / 10) := by omega
  have hTwo : 2 ^ q ≤ (2 ^ 10) ^ (t / 10) := by
    have h3 : (2 ^ 10) ^ (t / 10) = 2 ^ (10 * (t / 10)) := by rw [← Nat.pow_mul]
    rw [h3]
    exact Nat.pow_le_pow_right (by decide) hDiv
  calc 2 * (1500 ^ 4000 * t ^ 57200 * (3 ^ 1000) ^ t)
      = (2 * (1500 ^ 4000 * t ^ 57200)) * (3 ^ 1000) ^ t := by ac_rfl
    _ < 2 ^ q * (3 ^ 1000) ^ t := Nat.mul_lt_mul_of_pos_right hA (Nat.pow_pos (by decide))
    _ ≤ (2 ^ 10) ^ (t / 10) * (3 ^ 1000) ^ t := Nat.mul_le_mul_right _ hTwo
    _ ≤ (2 ^ 1586) ^ t := hGain

/-- **First size bound.** If `s ≥ 100000001` and `s < 4 * r`, then `node^100 < 3^(37 * r)`. -/
theorem node_pow_hundred_lt_three_pow {node s r : Nat}
    (hs : 100000001 ≤ s) (hr : s ≤ 4 * r + 3)
    (h : node ^ 100 * 2 ^ (100 * r) < 1500 ^ 100 * s ^ 1430 * 3 ^ (100 * r)) :
    node ^ 100 < 3 ^ (37 * r) := by
  by_cases hLt : node ^ 100 < 3 ^ (37 * r)
  · exact hLt
  · exfalso
    have hGe : 3 ^ (37 * r) ≤ node ^ 100 := by omega
    have hLower : 3 ^ (37 * r) * 2 ^ (100 * r) ≤ node ^ 100 * 2 ^ (100 * r) :=
      Nat.mul_le_mul_right _ hGe
    have hContra : 3 ^ (37 * r) * 2 ^ (100 * r) < 1500 ^ 100 * s ^ 1430 * 3 ^ (100 * r) :=
      Nat.lt_of_le_of_lt hLower h
    have hFour := Nat.pow_lt_pow_left hContra (by decide : 4 ≠ 0)
    have hL : (3 ^ (37 * r) * 2 ^ (100 * r)) ^ 4 = 3 ^ (148 * r) * 2 ^ (400 * r) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
        show 37 * r * 4 = 148 * r by omega, show 100 * r * 4 = 400 * r by omega]
    have hR : (1500 ^ 100 * s ^ 1430 * 3 ^ (100 * r)) ^ 4 =
        1500 ^ 400 * s ^ 5720 * 3 ^ (400 * r) := by
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul,
        show 100 * r * 4 = 400 * r by omega]
    rw [hL, hR] at hFour
    -- cancel 3^(148 r)
    have hSplit : 3 ^ (400 * r) = 3 ^ (148 * r) * 3 ^ (252 * r) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    have hFour' : 3 ^ (148 * r) * 2 ^ (400 * r) <
        3 ^ (148 * r) * (1500 ^ 400 * s ^ 5720 * 3 ^ (252 * r)) := by
      rw [hSplit] at hFour
      simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hFour
    have hCancel : 2 ^ (400 * r) < 1500 ^ 400 * s ^ 5720 * 3 ^ (252 * r) :=
      Nat.lt_of_mul_lt_mul_left hFour'
    have hsLe : s ≤ 4 * r + 3 := hr
    have hS : s ^ 5720 ≤ (4 * r + 3) ^ 5720 := Nat.pow_le_pow_left hsLe _
    have hTwo : (4 * r + 3) ^ 5720 ≤ 2 * (4 * r) ^ 5720 :=
      add_pow_le_two_mul_pow (by omega)
    have hBig : 2 ^ (400 * r) < 2 * (1500 ^ 400 * (4 * r) ^ 5720 * 3 ^ (252 * r)) := by
      calc 2 ^ (400 * r) < 1500 ^ 400 * s ^ 5720 * 3 ^ (252 * r) := hCancel
        _ ≤ 1500 ^ 400 * (4 * r + 3) ^ 5720 * 3 ^ (252 * r) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hS)
        _ ≤ 1500 ^ 400 * (2 * (4 * r) ^ 5720) * 3 ^ (252 * r) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hTwo)
        _ = 2 * (1500 ^ 400 * (4 * r) ^ 5720 * 3 ^ (252 * r)) := by ac_rfl
    have hStrong := strong_first_size_comparison_slack (t := 4 * r) (by omega)
    have hA : (3 ^ 63) ^ (4 * r) = 3 ^ (252 * r) := by
      rw [← Nat.pow_mul]
      congr 1
      omega
    have hB : (2 ^ 100) ^ (4 * r) = 2 ^ (400 * r) := by
      rw [← Nat.pow_mul]
      congr 1
      omega
    rw [hA, hB] at hStrong
    omega

/-- **Second size bound.** If `s ≥ 100000001` and `s < 4 * r`, then `node^1000 < 2^(586 * r)`. -/
theorem node_pow_thousand_lt_two_pow {node s r : Nat}
    (hs : 100000001 ≤ s) (hr : s ≤ 4 * r + 3)
    (h : node ^ 1000 * 2 ^ (1000 * r) < 1500 ^ 1000 * s ^ 14300 * 3 ^ (1000 * r)) :
    node ^ 1000 < 2 ^ (586 * r) := by
  by_cases hLt : node ^ 1000 < 2 ^ (586 * r)
  · exact hLt
  · exfalso
    have hGe : 2 ^ (586 * r) ≤ node ^ 1000 := by omega
    have hLower : 2 ^ (586 * r) * 2 ^ (1000 * r) ≤ node ^ 1000 * 2 ^ (1000 * r) :=
      Nat.mul_le_mul_right _ hGe
    have hSum : 2 ^ (586 * r) * 2 ^ (1000 * r) = 2 ^ (1586 * r) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [hSum] at hLower
    have hContra : 2 ^ (1586 * r) < 1500 ^ 1000 * s ^ 14300 * 3 ^ (1000 * r) :=
      Nat.lt_of_le_of_lt hLower h
    have hFour := Nat.pow_lt_pow_left hContra (by decide : 4 ≠ 0)
    have hL : (2 ^ (1586 * r)) ^ 4 = 2 ^ (6344 * r) := by
      rw [← Nat.pow_mul]
      congr 1
      omega
    have hR : (1500 ^ 1000 * s ^ 14300 * 3 ^ (1000 * r)) ^ 4 =
        1500 ^ 4000 * s ^ 57200 * 3 ^ (4000 * r) := by
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul,
        show 1000 * r * 4 = 4000 * r by omega]
    rw [hL, hR] at hFour
    have hsLe : s ≤ 4 * r + 3 := hr
    have hS : s ^ 57200 ≤ (4 * r + 3) ^ 57200 := Nat.pow_le_pow_left hsLe _
    have hTwo : (4 * r + 3) ^ 57200 ≤ 2 * (4 * r) ^ 57200 :=
      add_pow_le_two_mul_pow (by omega)
    have hBig : 2 ^ (6344 * r) < 2 * (1500 ^ 4000 * (4 * r) ^ 57200 * 3 ^ (4000 * r)) := by
      calc 2 ^ (6344 * r) < 1500 ^ 4000 * s ^ 57200 * 3 ^ (4000 * r) := hFour
        _ ≤ 1500 ^ 4000 * (4 * r + 3) ^ 57200 * 3 ^ (4000 * r) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hS)
        _ ≤ 1500 ^ 4000 * (2 * (4 * r) ^ 57200) * 3 ^ (4000 * r) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hTwo)
        _ = 2 * (1500 ^ 4000 * (4 * r) ^ 57200 * 3 ^ (4000 * r)) := by ac_rfl
    have hStrong := strong_second_size_comparison_slack (t := 4 * r) (by omega)
    have hA : (3 ^ 1000) ^ (4 * r) = 3 ^ (4000 * r) := by
      rw [← Nat.pow_mul]
      congr 1
      omega
    have hB : (2 ^ 1586) ^ (4 * r) = 2 ^ (6344 * r) := by
      rw [← Nat.pow_mul]
      congr 1
      omega
    rw [hA, hB] at hStrong
    omega
/-! ## The red count of the closed return exceeds a quarter of the step count -/

/-- Doublings plus red shoots make twice the number of shoots. -/
theorem totalDoublings_add_redShootCount (word : LimbWord) :
    totalDoublings word + redShootCount word = 2 * word.length := by
  induction word with
  | nil => rfl
  | cons shoot rest ih =>
    cases shoot <;> simp [totalDoublings, redShootCount, doublingCost] <;> omega

/-- If `4 * red ≤ s`, then four times the total halvings is at least `7 * s + 8`. -/
theorem four_mul_halvings_ge {s red halvings : Nat}
    (hSum : halvings + red = 2 * s + 2) (hRed : 4 * red ≤ s) :
    7 * s + 8 ≤ 4 * halvings := by
  omega

/-- **Red count above a quarter.** If the product bound holds for `s` steps with `halvings`
total halvings, and `halvings + red = 2 * s + 2`, then `s < 4 * red`. -/
theorem red_count_gt_quarter {s red halvings : Nat}
    (hProduct : 3 ^ s * 2 ^ halvings ≤ 10 ^ s)
    (hSum : halvings + red = 2 * s + 2) :
    s < 4 * red := by
  by_cases hLt : s < 4 * red
  · exact hLt
  · exfalso
    have hRed : 4 * red ≤ s := by omega
    have hFour := four_mul_halvings_ge hSum hRed
    have hPow := Nat.pow_le_pow_left hProduct 4
    have hL : (3 ^ s * 2 ^ halvings) ^ 4 = 81 ^ s * 2 ^ (4 * halvings) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm s 4, Nat.pow_mul,
        Nat.mul_comm halvings 4]
    have hR : (10 ^ s) ^ 4 = 10000 ^ s := by
      rw [← Nat.pow_mul, Nat.mul_comm s 4, Nat.pow_mul]
    rw [hL, hR] at hPow
    have hLow : 2 ^ (7 * s + 8) ≤ 2 ^ (4 * halvings) := Nat.pow_le_pow_right (by decide) hFour
    have hChain : 81 ^ s * 2 ^ (7 * s + 8) ≤ 10000 ^ s :=
      Nat.le_trans (Nat.mul_le_mul_left _ hLow) hPow
    have hSplit : 2 ^ (7 * s + 8) = 256 * 128 ^ s := by
      rw [Nat.pow_add, Nat.mul_comm (2 ^ (7 * s)) (2 ^ 8), Nat.mul_comm 7 s, Nat.pow_mul]
      rw [← Nat.pow_mul, Nat.mul_comm s 7, show (128 : Nat) ^ s = 2 ^ (7 * s) by rw [show (128:Nat) = 2 ^ 7 from rfl, ← Nat.pow_mul]]
    rw [hSplit] at hChain
    have hChain' : 256 * (81 * 128) ^ s ≤ 10000 ^ s := by
      rw [Nat.mul_pow]; simp only [Nat.mul_assoc, Nat.mul_comm] at hChain ⊢; exact hChain
    have hGrow : 10000 ^ s < 256 * 10368 ^ s := by
      have h1 : 10000 ^ s < 10368 ^ s ∨ s = 0 := by
        rcases Nat.eq_zero_or_pos s with h0 | hpos
        · exact Or.inr h0
        · exact Or.inl (Nat.pow_lt_pow_left (by decide) (by omega))
      rcases h1 with hlt | h0
      · have : 10368 ^ s ≤ 256 * 10368 ^ s := by
          have := Nat.mul_le_mul_right (10368 ^ s) (show 1 ≤ 256 by decide)
          omega
        omega
      · subst h0
        decide
    have hEq : (81 * 128 : Nat) = 10368 := by decide
    rw [hEq] at hChain'
    omega

/-- The red shoots of a word followed by one green shoot and then red shoots. -/
theorem redShootCount_append_green_reds (word : LimbWord) (count : Nat) :
    redShootCount (word ++ SegmentStep.longStep :: List.replicate count SegmentStep.shortStep) =
      redShootCount word + count := by
  rw [redShootCount_append]
  simp [redShootCount, redShootCount_replicate_short]

/-- **Red count of the closed return, green start.** The walk from the seed to the bearer is the
initial green run followed by the tail, so it has exactly the red shoots of the tail. -/
theorem greenStart_closed_red_count (greenCount : Nat) (tail : LimbWord) :
    redShootCount (List.replicate greenCount SegmentStep.longStep ++ tail) = redShootCount tail := by
  rw [redShootCount_append, redShootCount_replicate_long, Nat.zero_add]

/-- **Red count of the closed return, red start.** The walk from the seed to the bearer, followed by
the omitted part (one green shoot and the final red run), is the initial red run, one longer than
the final red run, followed by the initial green run and the tail. So it has one more red shoot
than the tail. -/
theorem redStart_closed_red_count {closed omitted beforeBearer tail : LimbWord} {finalRedCount greenCount : Nat}
    (hSplit : closed ++ omitted = beforeBearer ++ tail)
    (hOmitted : omitted = SegmentStep.longStep :: List.replicate finalRedCount SegmentStep.shortStep)
    (hBefore : beforeBearer =
      List.replicate (finalRedCount + 1) SegmentStep.shortStep ++
        List.replicate greenCount SegmentStep.longStep) :
    redShootCount closed = redShootCount tail + 1 := by
  have hLeft : redShootCount (closed ++ omitted) = redShootCount closed + finalRedCount := by
    rw [hOmitted]
    exact redShootCount_append_green_reds closed finalRedCount
  have hRight : redShootCount (beforeBearer ++ tail) = finalRedCount + 1 + redShootCount tail := by
    rw [redShootCount_append, hBefore, redShootCount_append, redShootCount_replicate_short,
      redShootCount_replicate_long, Nat.add_zero]
  rw [hSplit, hRight] at hLeft
  omega

/-- The one-halving steps of the closed return are at most the red shoots of its walk. -/
theorem closed_return_oneHalving_le_red {init : LimbWord} {shoot : SegmentStep} :
    oneHalvingCount (forwardValuations init ++ [doublingCost shoot + 2]) ≤
      redShootCount (init ++ [shoot]) := by
  rw [closed_return_oneHalving_eq_red, redShootCount_append_shoot]
  omega

/-! ## The omitted part after the bearer stays below the seed -/

/-- Every node of a red run is at most its start. -/
theorem redRun_nodes_le_start : ∀ (count start finish : Nat) (nodes : List Nat),
    WalkNodes (List.replicate count SegmentStep.shortStep) start finish nodes →
    ∀ node ∈ nodes, node ≤ start := by
  intro count
  induction count with
  | zero =>
    intro start finish nodes hNodes node hMem
    cases hNodes
    simp at hMem
    omega
  | succ count ih =>
    intro start finish nodes hNodes node hMem
    rw [replicate_short_succ] at hNodes
    cases hNodes with
    | redShoot hStep hNodesRest =>
      simp only [List.mem_cons] at hMem
      rcases hMem with hEq | hIn
      · omega
      · have hLe := ih _ finish _ hNodesRest node hIn
        omega

/-- **Omitted nodes are below the seed.** For a red start the bearer feeds the last green, whose
child `lastGreenNode` is followed by `finalRedCount` red shoots to the vine. Every node from the
bearer to the vine is below the planted seed `4 * bearer + 1`. -/
theorem omitted_nodes_below_seed {bearer lastGreenNode vine finalRedCount seed : Nat}
    {nodes : List Nat}
    (hSeed : seed = 4 * bearer + 1)
    (hGreen : 3 * lastGreenNode + 1 = 4 * bearer)
    (hNodes : WalkNodes (SegmentStep.longStep :: List.replicate finalRedCount SegmentStep.shortStep)
      bearer vine nodes) :
    ∀ node ∈ nodes, node < seed := by
  cases hNodes with
  | greenShoot hStepNodes hRest =>
    intro node hMem
    simp only [List.mem_cons] at hMem
    rcases hMem with hEq | hIn
    · omega
    · have hLe := redRun_nodes_le_start finalRedCount _ vine _ hRest node hIn
      omega

/-! ## Size bounds for the nodes of a self-graft -/

/-- A node at most `bound` inherits a strict power bound of `bound`. -/
theorem pow_lt_of_le_of_pow_lt {node bound exponent limit : Nat} (hLe : node ≤ bound)
    (hBound : bound ^ exponent < limit) : node ^ exponent < limit :=
  Nat.lt_of_le_of_lt (Nat.pow_le_pow_left hLe exponent) hBound

/-- **Size bounds for every node of the closed return of a self-graft, and for every node below
the seed.** Let `word` be the walk from the planted seed to the bearer, and let `r` be the red
count of the tail. If the red shoots of `word` are at most `r + 1`, then every node on the walk
from the seed to the node before the bearer, the seed itself, and every node below the seed,
satisfies `node^100 < 3^(37 r)` and `node^1000 < 2^(586 r)`. The only hypothesis beyond the
self-graft data is the published bound. -/
theorem selfGraft_node_size_bounds
    (hPublished : SimonsDeWegerClosedReturnBounds)
    {word init : LimbWord} {shoot : SegmentStep} {seed bearer before r node : Nat}
    {nodesInit : List Nat}
    (hWalk : WalksTo word seed bearer)
    (hSeed : seed = 4 * bearer + 1)
    (hBearer : 1 ≤ bearer)
    (hWord : word = init ++ [shoot])
    (hInitWalk : WalksTo init seed before)
    (hNodesInit : WalkNodes init seed before nodesInit)
    (hRed : redShootCount word ≤ r + 1)
    (hNode : node ∈ nodesInit ++ [seed] ∨ node ≤ seed) :
    node ^ 100 < 3 ^ (37 * r) ∧ node ^ 1000 < 2 ^ (586 * r) := by
  obtain ⟨nodesInit', valuations, before', init', shoot', hClosed, hLen, hWord', hInit, hNodesInit',
    hVals, hLast⟩ := selfGraft_closed_return hWalk hSeed
  have hInitEq : init' = init := by
    have hEq : init' ++ [shoot'] = init ++ [shoot] := by rw [← hWord', ← hWord]
    have hDrop := congrArg List.dropLast hEq
    simpa using hDrop
  subst hInitEq
  have hBefore : before' = before := walksTo_deterministic _ _ _ _ hInit hInitWalk
  subst hBefore
  have hNodesEq : nodesInit' = nodesInit := walkNodes_unique hNodesInit' hNodesInit
  rw [← hNodesEq] at hNodesInit
  have hSeedOdd : seed % 2 = 1 := by omega
  have hOddInit : ∀ member ∈ nodesInit', member % 2 = 1 := walkNodes_odd hNodesInit hSeedOdd
  have hOdd : ∀ member ∈ nodesInit' ++ [seed], member % 2 = 1 := by
    intro member hMem
    rcases mem_append_singleton hMem with hIn | hEq
    · exact hOddInit member hIn
    · subst hEq
      exact hSeedOdd
  have hSeedMem : seed ∈ nodesInit' ++ [seed] := by simp
  have hSeedGe : 5 ≤ seed := by omega
  have hNoOne := closed_return_no_one hClosed hOdd hSeedMem hSeedGe
  obtain ⟨leastOdd, hLeastMem, hLeastLe⟩ := exists_least_member (nodesInit' ++ [seed]) (by simp)
  have hLeast : LeastOddOf (nodesInit' ++ [seed]) leastOdd := by
    refine ⟨hLeastMem, ?_⟩
    intro member hMem
    have hOddMember := hOdd member hMem
    have hNotOne : member ≠ 1 := fun hEq => hNoOne (hEq ▸ hMem)
    have hPos : 1 ≤ member := by omega
    exact ⟨hOddMember, by omega, hLeastLe member hMem⟩
  have hVal : ∀ valuation ∈ valuations, 1 ≤ valuation := by
    intro valuation hMem
    rw [hVals, List.mem_append] at hMem
    rcases hMem with hIn | hEq
    · rcases forwardValuations_one_or_two init' valuation hIn with h1 | h2 <;> omega
    · simp at hEq
      omega
  obtain ⟨hSteps, hLeastBound⟩ :=
    hPublished (nodesInit' ++ [seed]) valuations leastOdd hClosed hVal hLeast ⟨seed, hSeedMem, by omega⟩
  have hGe : ∀ member ∈ nodesInit' ++ [seed], 3 ≤ member :=
    fun member hMem => (hLeast.2 member hMem).2.1
  have hProduct := closed_return_product_bound hClosed hGe
  rw [valuationPower_eq_two_pow_sum, hVals, closed_return_halving_sum, ← hWord'] at hProduct
  rw [← hVals, hLen] at hProduct
  have hCount := totalDoublings_add_redShootCount word
  have hQuarter : word.length < 4 * redShootCount word :=
    red_count_gt_quarter hProduct (by omega)
  have hQuarterR : word.length ≤ 4 * r + 3 := by omega
  have hLarge : 100000001 ≤ word.length := by omega
  have hOneHalving : oneHalvingCount valuations ≤ r + 1 := by
    rw [hVals]
    have hLe := closed_return_oneHalving_le_red (init := init') (shoot := shoot')
    rw [← hWord'] at hLe
    omega
  have hLeastPos : 1 ≤ leastOdd := by
    have := (hLeast.2 leastOdd hLeastMem).2.1
    omega
  have hBoundOf : ∀ member, member ∈ nodesInit' ++ [seed] →
      member ^ 100 < 3 ^ (37 * r) ∧ member ^ 1000 < 2 ^ (586 * r) := by
    intro member hMem
    have hGrowth := closed_return_growth hClosed hVal hLeastMem hMem
    have hTen := node_power_bound_of_growth hGrowth hOneHalving hLeastBound hLeastPos
    rw [hLen] at hTen
    exact ⟨node_pow_hundred_lt_three_pow hLarge hQuarterR (node_hundredth_bound hTen),
      node_pow_thousand_lt_two_pow hLarge hQuarterR (node_thousandth_bound hTen)⟩
  have hSeedBound := hBoundOf seed hSeedMem
  rcases hNode with hMem | hLe
  · rw [← hNodesEq] at hMem
    exact hBoundOf node hMem
  · exact ⟨pow_lt_of_le_of_pow_lt hLe hSeedBound.1, pow_lt_of_le_of_pow_lt hLe hSeedBound.2⟩


/-! ## From power bounds to the size bounds of the vine-joint restriction -/

/-- If `node^100 < 3^(37 r)` and `37 r ≤ 100 * length`, then `node < 3^length`. -/
theorem lt_three_pow_of_pow_hundred_lt {node r length : Nat}
    (h : node ^ 100 < 3 ^ (37 * r)) (hLength : 37 * r ≤ 100 * length) :
    node < 3 ^ length := by
  by_cases hLt : node < 3 ^ length
  · exact hLt
  · exfalso
    have hGe : 3 ^ length ≤ node := by omega
    have hPow : (3 ^ length) ^ 100 ≤ node ^ 100 := Nat.pow_le_pow_left hGe 100
    have hLow : 3 ^ (37 * r) ≤ (3 ^ length) ^ 100 := by
      rw [← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- If `node^1000 < 2^(586 r)` and `586 r ≤ 1000 * exponent`, then `node < 2^exponent`. -/
theorem lt_two_pow_of_pow_thousand_lt {node r exponent : Nat}
    (h : node ^ 1000 < 2 ^ (586 * r)) (hExponent : 586 * r ≤ 1000 * exponent) :
    node < 2 ^ exponent := by
  by_cases hLt : node < 2 ^ exponent
  · exact hLt
  · exfalso
    have hGe : 2 ^ exponent ≤ node := by omega
    have hPow : (2 ^ exponent) ^ 1000 ≤ node ^ 1000 := Nat.pow_le_pow_left hGe 1000
    have hLow : 2 ^ (586 * r) ≤ (2 ^ exponent) ^ 1000 := by
      rw [← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- If `node^100 < 3^(37 r)` and `37 r ≤ 100 * (tail length + 1)`, then the node is below the
row spacing `2 * 3^(tail length + 1)`. -/
theorem lt_row_spacing_of_pow_hundred_lt {node r length : Nat}
    (h : node ^ 100 < 3 ^ (37 * r)) (hLength : 37 * r ≤ 100 * (length + 1)) :
    node < 2 * 3 ^ (length + 1) := by
  have := lt_three_pow_of_pow_hundred_lt h hLength
  have hPos : 0 < 3 ^ (length + 1) := Nat.pow_pos (by decide)
  omega

/-- The node list of a walk ending in one shoot is the node list of the preceding walk, followed
by the finish. -/
theorem walkNodes_append_shoot_split :
    ∀ {init : LimbWord} {shoot : SegmentStep} {start before finish : Nat}
      {nodesInit nodes : List Nat},
      WalkNodes init start before nodesInit →
      WalkNodes (init ++ [shoot]) start finish nodes →
      nodes = nodesInit ++ [finish] := by
  intro init
  induction init with
  | nil =>
    intro shoot start before finish nodesInit nodes hInit hNodes
    cases hInit
    cases hNodes with
    | greenShoot _ hRest =>
      cases hRest
      rfl
    | redShoot _ hRest =>
      cases hRest
      rfl
  | cons head rest ih =>
    intro shoot start before finish nodesInit nodes hInit hNodes
    simp only [List.cons_append] at hNodes
    match head, hInit, hNodes with
    | SegmentStep.longStep, WalkNodes.greenShoot hStepInit hInitRest,
        WalkNodes.greenShoot hStepNodes hRestNodes =>
      rename_i n1 l1 n2 l2
      have hSame : n1 = n2 := by omega
      subst hSame
      rw [ih hInitRest hRestNodes]
      rfl
    | SegmentStep.shortStep, WalkNodes.redShoot hStepInit hInitRest,
        WalkNodes.redShoot hStepNodes hRestNodes =>
      rename_i n1 l1 n2 l2
      have hSame : n1 = n2 := by omega
      subst hSame
      rw [ih hInitRest hRestNodes]
      rfl

/-- Every node of a walk, except possibly its finish, lies on the walk without its last shoot. -/
theorem walk_node_mem_init_or_finish {word init : LimbWord} {shoot : SegmentStep}
    {start finish before : Nat} {nodes nodesInit : List Nat} {node : Nat}
    (hWord : word = init ++ [shoot])
    (hWalk : WalksTo word start finish)
    (_hInitWalk : WalksTo init start before)
    (hNodes : WalkNodes word start finish nodes)
    (hNodesInit : WalkNodes init start before nodesInit)
    (hMem : node ∈ nodes) :
    node ∈ nodesInit ∨ node = finish := by
  subst hWord
  have hSplit := walkNodes_append_shoot_split hNodesInit hNodes
  rw [hSplit] at hMem
  exact mem_append_singleton hMem

/-! ## The published bounds give the size bounds of claim 8 -/

/-- **Size bounds for every node on the walk from the planted seed to the bearer.**
The only outside hypothesis is the published bound on closed returns. -/
theorem selfGraft_walk_node_size_bounds
    (hPublished : SimonsDeWegerClosedReturnBounds)
    {word init : LimbWord} {shoot : SegmentStep} {seed bearer before r node : Nat}
    {nodesInit nodes : List Nat}
    (hWalk : WalksTo word seed bearer)
    (hSeed : seed = 4 * bearer + 1)
    (hBearer : 1 ≤ bearer)
    (hWord : word = init ++ [shoot])
    (hInitWalk : WalksTo init seed before)
    (hNodesInit : WalkNodes init seed before nodesInit)
    (hNodes : WalkNodes word seed bearer nodes)
    (hRed : redShootCount word ≤ r + 1)
    (hNode : node ∈ nodes) :
    node ^ 100 < 3 ^ (37 * r) ∧ node ^ 1000 < 2 ^ (586 * r) := by
  rcases walk_node_mem_init_or_finish hWord hWalk hInitWalk hNodes hNodesInit hNode with hIn | hEq
  · exact selfGraft_node_size_bounds hPublished hWalk hSeed hBearer hWord hInitWalk hNodesInit hRed
      (Or.inl (List.mem_append_left _ hIn))
  · subst hEq
    have hBearerLt : node < seed := by omega
    exact selfGraft_node_size_bounds hPublished hWalk hSeed hBearer hWord hInitWalk hNodesInit hRed
      (Or.inr (by omega))

/-- **First-row size bound from the published bounds.** If the joint lies on the walk from the
planted seed to the bearer, and `37 r ≤ 100 * (tail length + 1)`, then the joint is below the row
spacing. -/
theorem jointBelowRowSpacing_of_published
    (hPublished : SimonsDeWegerClosedReturnBounds)
    {word init tail : LimbWord} {shoot : SegmentStep} {seed bearer before joint : Nat}
    {nodesInit nodes : List Nat}
    (hWalk : WalksTo word seed bearer)
    (hSeed : seed = 4 * bearer + 1)
    (hBearer : 1 ≤ bearer)
    (hWord : word = init ++ [shoot])
    (hInitWalk : WalksTo init seed before)
    (hNodesInit : WalkNodes init seed before nodesInit)
    (hNodes : WalkNodes word seed bearer nodes)
    (hRed : redShootCount word ≤ redShootCount tail + 1)
    (hJoint : joint ∈ nodes)
    (hPortion : 37 * redShootCount tail ≤ 100 * (tail.length + 1)) :
    JointBelowRowSpacing tail joint := by
  have hBound := (selfGraft_walk_node_size_bounds hPublished hWalk hSeed hBearer hWord hInitWalk
    hNodesInit hNodes hRed hJoint).1
  exact lt_row_spacing_of_pow_hundred_lt hBound hPortion

/-- **End-portion size bounds from the published bounds.** If the joint and the vine each lie on
the walk from the planted seed to the bearer or below the seed, and the two portions are long
enough relative to the red count, then the joint and the vine lie below the portion moduli. -/
theorem endsBelowPortionModuli_of_published
    (hPublished : SimonsDeWegerClosedReturnBounds)
    {word init tail beginning ending : LimbWord} {shoot : SegmentStep}
    {seed bearer before joint vine : Nat}
    {nodesInit nodes : List Nat}
    (hWalk : WalksTo word seed bearer)
    (hSeed : seed = 4 * bearer + 1)
    (hBearer : 1 ≤ bearer)
    (hWord : word = init ++ [shoot])
    (hInitWalk : WalksTo init seed before)
    (hNodesInit : WalkNodes init seed before nodesInit)
    (hNodes : WalkNodes word seed bearer nodes)
    (hRed : redShootCount word ≤ redShootCount tail + 1)
    (hJoint : joint ∈ nodes ∨ joint ≤ seed)
    (hVine : vine ∈ nodes ∨ vine ≤ seed)
    (hBeginning : 37 * redShootCount tail ≤ 100 * beginning.length)
    (hEnding : 586 * redShootCount tail ≤ 1000 * (totalDoublings ending + 1)) :
    EndsBelowPortionModuli beginning ending joint vine := by
  constructor
  · have hBound : joint ^ 100 < 3 ^ (37 * redShootCount tail) := by
      rcases hJoint with hIn | hLe
      · exact (selfGraft_walk_node_size_bounds hPublished hWalk hSeed hBearer hWord hInitWalk
          hNodesInit hNodes hRed hIn).1
      · exact (selfGraft_node_size_bounds hPublished hWalk hSeed hBearer hWord hInitWalk hNodesInit
          hRed (Or.inr hLe)).1
    exact lt_three_pow_of_pow_hundred_lt hBound hBeginning
  · have hBound : vine ^ 1000 < 2 ^ (586 * redShootCount tail) := by
      rcases hVine with hIn | hLe
      · exact (selfGraft_walk_node_size_bounds hPublished hWalk hSeed hBearer hWord hInitWalk
          hNodesInit hNodes hRed hIn).2
      · exact (selfGraft_node_size_bounds hPublished hWalk hSeed hBearer hWord hInitWalk hNodesInit
          hRed (Or.inr hLe)).2
    exact lt_two_pow_of_pow_thousand_lt hBound hEnding

/-- **Small red counts are excluded by the published bounds.** If the walk from the planted seed
to the bearer has at most `r + 1` red shoots, and `4 * (r + 1) ≤ 100000000`, then there is no
such self-graft. -/
theorem selfGraft_excluded_by_small_red_count
    (hPublished : SimonsDeWegerClosedReturnBounds)
    {word : LimbWord} {seed bearer r : Nat}
    (hWalk : WalksTo word seed bearer)
    (hSeed : seed = 4 * bearer + 1)
    (hBearer : 1 ≤ bearer)
    (hRed : redShootCount word ≤ r + 1)
    (hSmall : 4 * (r + 1) ≤ 100000000) : False := by
  obtain ⟨nodesInit, valuations, before, init, shoot, hClosed, hLen, hWord, hInit, hNodesInit,
    hVals, hLast⟩ := selfGraft_closed_return hWalk hSeed
  have hSeedOdd : seed % 2 = 1 := by omega
  have hOddInit : ∀ member ∈ nodesInit, member % 2 = 1 := walkNodes_odd hNodesInit hSeedOdd
  have hOdd : ∀ member ∈ nodesInit ++ [seed], member % 2 = 1 := by
    intro member hMem
    rcases mem_append_singleton hMem with hIn | hEq
    · exact hOddInit member hIn
    · subst hEq
      exact hSeedOdd
  have hSeedMem : seed ∈ nodesInit ++ [seed] := by simp
  have hSeedGe : 5 ≤ seed := by omega
  have hNoOne := closed_return_no_one hClosed hOdd hSeedMem hSeedGe
  obtain ⟨leastOdd, hLeastMem, hLeastLe⟩ := exists_least_member (nodesInit ++ [seed]) (by simp)
  have hLeast : LeastOddOf (nodesInit ++ [seed]) leastOdd := by
    refine ⟨hLeastMem, ?_⟩
    intro member hMem
    have hOddMember := hOdd member hMem
    have hNotOne : member ≠ 1 := fun hEq => hNoOne (hEq ▸ hMem)
    have hPos : 1 ≤ member := by omega
    exact ⟨hOddMember, by omega, hLeastLe member hMem⟩
  have hVal : ∀ valuation ∈ valuations, 1 ≤ valuation := by
    intro valuation hMem
    rw [hVals, List.mem_append] at hMem
    rcases hMem with hIn | hEq
    · rcases forwardValuations_one_or_two init valuation hIn with h1 | h2 <;> omega
    · simp at hEq
      omega
  obtain ⟨hSteps, _⟩ :=
    hPublished (nodesInit ++ [seed]) valuations leastOdd hClosed hVal hLeast ⟨seed, hSeedMem, by omega⟩
  have hGe : ∀ member ∈ nodesInit ++ [seed], 3 ≤ member :=
    fun member hMem => (hLeast.2 member hMem).2.1
  have hProduct := closed_return_product_bound hClosed hGe
  rw [valuationPower_eq_two_pow_sum, hVals, closed_return_halving_sum, ← hWord] at hProduct
  rw [← hVals, hLen] at hProduct
  have hCount := totalDoublings_add_redShootCount word
  have hQuarter : word.length < 4 * redShootCount word :=
    red_count_gt_quarter hProduct (by omega)
  omega

/-- The tail `R2G1R2` has four red shoots. -/
theorem tailRedTwoGreenOneRedTwo_red_count : redShootCount tailRedTwoGreenOneRedTwo = 4 := by
  decide

/-- **The published bounds exclude a self-graft through `R2G1R2`.** If the walk from the planted
seed to the bearer has at most one more red shoot than the tail, the published bounds rule out
the self-graft, because four red shoots are far too few for more than `10^8` odd steps. -/
theorem tailRedTwoGreenOneRedTwo_excluded_of_published
    (hPublished : SimonsDeWegerClosedReturnBounds)
    {word : LimbWord} {seed bearer : Nat}
    (hWalk : WalksTo word seed bearer)
    (hSeed : seed = 4 * bearer + 1)
    (hBearer : 1 ≤ bearer)
    (hRed : redShootCount word ≤ redShootCount tailRedTwoGreenOneRedTwo + 1) : False := by
  rw [tailRedTwoGreenOneRedTwo_red_count] at hRed
  exact selfGraft_excluded_by_small_red_count hPublished hWalk hSeed hBearer hRed (by decide)

/-- **End-to-end first-row restriction from the published bounds.** The published bounds are the
only outside hypothesis. If the joint of a hypothetical self-graft lies on the walk from the
planted seed to the bearer, the walk has at most one more red shoot than the tail, and
`37 r ≤ 100 * (tail length + 1)`, then a mismatch between the first odd row and the pairing rules
out the self-graft. -/
theorem selfGraft_excluded_by_first_row_of_published
    (hPublished : SimonsDeWegerClosedReturnBounds)
    {word init tail : LimbWord} {shoot : SegmentStep}
    {seed bearer before joint vine firstJoint firstVine greenCount startExp node : Nat}
    {nodesInit nodes : List Nat}
    (hWalk : WalksTo word seed bearer)
    (hSeed : seed = 4 * bearer + 1)
    (hBearer : 1 ≤ bearer)
    (hWord : word = init ++ [shoot])
    (hInitWalk : WalksTo init seed before)
    (hNodesInit : WalkNodes init seed before nodesInit)
    (hNodes : WalkNodes word seed bearer nodes)
    (hRed : redShootCount word ≤ redShootCount tail + 1)
    (hJointMem : joint ∈ nodes)
    (hPortion : 37 * redShootCount tail ≤ 100 * (tail.length + 1))
    (hFirstWalk : WalksTo tail firstJoint firstVine)
    (hFirstOdd : firstJoint % 2 = 1) (hFirstVine : firstVine % 3 = 0)
    (hFirstSmallest : ∀ otherJoint otherVine, WalksTo tail otherJoint otherVine →
      otherJoint % 2 = 1 → otherVine % 3 = 0 → firstJoint ≤ otherJoint)
    (hTailWalk : WalksTo tail joint vine)
    (hJointOdd : joint % 2 = 1) (hVineMod : vine % 3 = 0)
    (hGreenWalk : WalksTo (List.replicate greenCount SegmentStep.longStep) node joint)
    (hNode : node = 2 ^ startExp * vine + 1)
    (hJointRed : joint % 3 = 2)
    (hStart : startExp = 1 ∨ startExp = 2)
    (hVinePos : vine ≠ 0)
    (hMismatch : firstJoint ≠ requiredJoint firstVine) : False := by
  have hBound := jointBelowRowSpacing_of_published hPublished hWalk hSeed hBearer hWord hInitWalk
    hNodesInit hNodes hRed hJointMem hPortion
  exact selfGraft_excluded_by_first_row hFirstWalk hFirstOdd hFirstVine hFirstSmallest hTailWalk
    hJointOdd hVineMod hBound hGreenWalk hNode hJointRed hStart hVinePos hMismatch

/-- **End-to-end reading from the two ends, from the published bounds.** The published bounds are
the only outside hypothesis. -/
theorem selfGraft_excluded_by_end_portions_of_published
    (hPublished : SimonsDeWegerClosedReturnBounds)
    {word init tail beginning middle ending : LimbWord} {shoot : SegmentStep}
    {seed bearer before joint vine greenCount startExp node knownJoint knownJointEnd knownEndStart
      knownVine : Nat}
    {nodesInit nodes : List Nat}
    (hWalk : WalksTo word seed bearer)
    (hSeed : seed = 4 * bearer + 1)
    (hBearer : 1 ≤ bearer)
    (hWord : word = init ++ [shoot])
    (hInitWalk : WalksTo init seed before)
    (hNodesInit : WalkNodes init seed before nodesInit)
    (hNodes : WalkNodes word seed bearer nodes)
    (hRed : redShootCount word ≤ redShootCount tail + 1)
    (hJointMem : joint ∈ nodes ∨ joint ≤ seed)
    (hVineMem : vine ∈ nodes ∨ vine ≤ seed)
    (hBeginning : 37 * redShootCount tail ≤ 100 * beginning.length)
    (hEnding : 586 * redShootCount tail ≤ 1000 * (totalDoublings ending + 1))
    (hTail : tail = beginning ++ middle ++ ending)
    (hTailWalk : WalksTo tail joint vine)
    (hJointOdd : joint % 2 = 1)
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
  have hBounds := endsBelowPortionModuli_of_published (beginning := beginning) (ending := ending)
    hPublished hWalk hSeed hBearer hWord hInitWalk hNodesInit hNodes hRed hJointMem hVineMem
    hBeginning hEnding
  subst hTail
  exact selfGraft_excluded_by_end_portions hTailWalk hJointOdd hBounds hGreenWalk hNode hJointRed
    hStart hVineOdd hVineThree hVinePos hKnownBegin hKnownJointSmall hKnownEnd hKnownEndOdd
    hKnownVineSmall hMismatch


/-! ## The red-count comparison for both starting colours -/

/-- **Green start.** If the walk from the planted seed to the bearer is the initial green run
followed by the tail, its red count is the red count of the tail. -/
theorem greenStart_red_count_le {word tail : LimbWord} {greenCount : Nat}
    (hWord : word = List.replicate greenCount SegmentStep.longStep ++ tail) :
    redShootCount word ≤ redShootCount tail + 1 := by
  rw [hWord, greenStart_closed_red_count]
  omega

/-- **Red start.** If the walk from the planted seed to the bearer, followed by the omitted part
(one green shoot and the final red run), is the initial red run, one longer than the final red
run, followed by the initial green run and the tail, then its red count is one more than the red
count of the tail. -/
theorem redStart_red_count_le {word omitted beforeBearer tail : LimbWord}
    {finalRedCount greenCount : Nat}
    (hSplit : word ++ omitted = beforeBearer ++ tail)
    (hOmitted : omitted = SegmentStep.longStep :: List.replicate finalRedCount SegmentStep.shortStep)
    (hBefore : beforeBearer =
      List.replicate (finalRedCount + 1) SegmentStep.shortStep ++
        List.replicate greenCount SegmentStep.longStep) :
    redShootCount word ≤ redShootCount tail + 1 := by
  rw [redStart_closed_red_count hSplit hOmitted hBefore]
  omega

/-- **`R2G1R2`, green start, from the published bounds.** -/
theorem tailRedTwoGreenOneRedTwo_greenStart_excluded_of_published
    (hPublished : SimonsDeWegerClosedReturnBounds)
    {word : LimbWord} {seed bearer greenCount : Nat}
    (hWalk : WalksTo word seed bearer)
    (hSeed : seed = 4 * bearer + 1)
    (hBearer : 1 ≤ bearer)
    (hWord : word = List.replicate greenCount SegmentStep.longStep ++ tailRedTwoGreenOneRedTwo) :
    False :=
  tailRedTwoGreenOneRedTwo_excluded_of_published hPublished hWalk hSeed hBearer
    (greenStart_red_count_le hWord)

/-- **`R2G1R2`, red start, from the published bounds.** -/
theorem tailRedTwoGreenOneRedTwo_redStart_excluded_of_published
    (hPublished : SimonsDeWegerClosedReturnBounds)
    {word omitted beforeBearer : LimbWord} {seed bearer finalRedCount greenCount : Nat}
    (hWalk : WalksTo word seed bearer)
    (hSeed : seed = 4 * bearer + 1)
    (hBearer : 1 ≤ bearer)
    (hSplit : word ++ omitted = beforeBearer ++ tailRedTwoGreenOneRedTwo)
    (hOmitted : omitted = SegmentStep.longStep :: List.replicate finalRedCount SegmentStep.shortStep)
    (hBefore : beforeBearer =
      List.replicate (finalRedCount + 1) SegmentStep.shortStep ++
        List.replicate greenCount SegmentStep.longStep) :
    False :=
  tailRedTwoGreenOneRedTwo_excluded_of_published hPublished hWalk hSeed hBearer
    (redStart_red_count_le hSplit hOmitted hBefore)

end LeanStructural

