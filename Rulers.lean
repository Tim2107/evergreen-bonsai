import Branching

/-!
# Rulers: 2-Adic (A001511 / A007814), 3-Adic (A051064), and 4-Adic Backward Green Rulers

Pure `Nat` formalization of:
- `twoAdicVal`, `threeAdicVal`, and `fourAdicVal` (`twoAdicVal m / 2`)
- `rulerTwoAdicWithZeros` (OEIS A007814), `rulerTwoAdic` (OEIS A001511), and `rulerThreeAdic` (OEIS A051064)
- Tim's dyadic mirror construction (`mirrorBuild`) with length, palindrome, exact valuation agreement,
  and zero-stripping theorems
- Exact correspondence between `shortShootDownHops` and `twoAdicVal`
- Exact correspondence between `longShootDownHops` and `rulerThreeAdic`
- Goldie's 4-adic backward green ruler (`longShootBackExtraHops`, `longShootBackTotalHops`) and
  exact **exit parity rule** (`twoAdicVal m` even → exits backward to red `3 mod 4`;
  `twoAdicVal m` odd → closes backward at a blue seed `5 mod 8`)
-/

namespace LeanStructural

/-- Exponent of the highest power of 2 dividing `n` (0 for `n = 0`). -/
def twoAdicVal : Nat → Nat
  | 0 => 0
  | n + 1 =>
    if (n + 1) % 2 = 0 then
      1 + twoAdicVal ((n + 1) / 2)
    else
      0
termination_by n => n

/-- Exponent of the highest power of 3 dividing `n` (0 for `n = 0`). -/
def threeAdicVal : Nat → Nat
  | 0 => 0
  | n + 1 =>
    if (n + 1) % 3 = 0 then
      1 + threeAdicVal ((n + 1) / 3)
    else
      0
termination_by n => n

/-- 4-adic valuation `v₄(m) = ⌊v₂(m)/2⌋`. -/
def fourAdicVal (m : Nat) : Nat :=
  twoAdicVal m / 2

/-- OEIS A007814: 2-adic ruler sequence with zeros kept (`0, 1, 0, 2, 0, 1, 0, 3, ...`). -/
def rulerTwoAdicWithZeros (n : Nat) : Nat :=
  twoAdicVal n

/-- OEIS A001511: 2-adic ruler function (`1, 2, 1, 3, 1, 2, 1, 4, ...`). -/
def rulerTwoAdic (n : Nat) : Nat :=
  twoAdicVal (2 * n)

/-- OEIS A051064: 3-adic ruler function (`1, 1, 2, 1, 1, 2, 1, 1, 3, ...`). -/
def rulerThreeAdic (n : Nat) : Nat :=
  threeAdicVal (3 * n)

theorem twoAdicVal_zero : twoAdicVal 0 = 0 := by
  rw [twoAdicVal]

theorem twoAdicVal_odd {n : Nat} (h : n % 2 = 1) : twoAdicVal n = 0 := by
  cases n with
  | zero => omega
  | succ k =>
    rw [twoAdicVal]
    have hne : (k + 1) % 2 ≠ 0 := by omega
    simp [hne]

theorem twoAdicVal_two_mul {n : Nat} (hPos : n > 0) :
    twoAdicVal (2 * n) = twoAdicVal n + 1 := by
  cases n with
  | zero => omega
  | succ k =>
    have hEq : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [hEq, twoAdicVal]
    have hEven : ((2 * k + 1) + 1) % 2 = 0 := by omega
    have hDiv : ((2 * k + 1) + 1) / 2 = k + 1 := by omega
    simp only [hEven, ↓reduceIte, hDiv]
    omega

theorem twoAdicVal_four_mul {n : Nat} (hPos : n > 0) :
    twoAdicVal (4 * n) = twoAdicVal n + 2 := by
  have hEq : 4 * n = 2 * (2 * n) := by omega
  rw [hEq, twoAdicVal_two_mul (by omega : 2 * n > 0), twoAdicVal_two_mul hPos]

theorem twoAdicVal_three_mul (n : Nat) :
    twoAdicVal (3 * n) = twoAdicVal n := by
  cases n with
  | zero => rw [Nat.mul_zero]
  | succ k =>
    by_cases hEven : (k + 1) % 2 = 0
    · have hHalfPos : (k + 1) / 2 > 0 := by omega
      have hMul : 3 * (k + 1) = 2 * (3 * ((k + 1) / 2)) := by omega
      have hSelf : k + 1 = 2 * ((k + 1) / 2) := by omega
      have hRhs : twoAdicVal (k + 1) = twoAdicVal ((k + 1) / 2) + 1 :=
        calc twoAdicVal (k + 1)
          _ = twoAdicVal (2 * ((k + 1) / 2)) := by rw [← hSelf]
          _ = twoAdicVal ((k + 1) / 2) + 1 := twoAdicVal_two_mul hHalfPos
      rw [hMul, twoAdicVal_two_mul (by omega : 3 * ((k + 1) / 2) > 0), hRhs]
      rw [twoAdicVal_three_mul ((k + 1) / 2)]
    · have hOdd1 : (k + 1) % 2 = 1 := by omega
      have hOdd2 : (3 * (k + 1)) % 2 = 1 := by omega
      rw [twoAdicVal_odd hOdd2, twoAdicVal_odd hOdd1]
termination_by n

theorem twoAdicVal_pow_two (k : Nat) : twoAdicVal (2 ^ k) = k := by
  induction k with
  | zero =>
    rw [Nat.pow_zero]
    exact twoAdicVal_odd (by decide : 1 % 2 = 1)
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_comm, twoAdicVal_two_mul (Nat.pow_pos (by decide : 0 < 2)), ih]

theorem rulerTwoAdic_eq_succ {n : Nat} (hPos : n > 0) :
    rulerTwoAdic n = twoAdicVal n + 1 := by
  unfold rulerTwoAdic
  exact twoAdicVal_two_mul hPos

theorem twoAdicVal_add_pow_two : ∀ (k m : Nat), 1 ≤ m → m < 2 ^ k →
    twoAdicVal (m + 2 ^ k) = twoAdicVal m := by
  intro k
  induction k with
  | zero =>
    intro m h1 h2
    simp at h2
    omega
  | succ k ih =>
    intro m h1 h2
    by_cases hEven : m % 2 = 0
    · have hHalfGe : 1 ≤ m / 2 := by omega
      have hHalfLt : m / 2 < 2 ^ k := by
        rw [Nat.pow_succ] at h2
        omega
      have hEq1 : m + 2 ^ (k + 1) = 2 * (m / 2 + 2 ^ k) := by
        rw [Nat.pow_succ]
        omega
      have hEq2 : m = 2 * (m / 2) := by omega
      have hRhs : twoAdicVal m = twoAdicVal (m / 2) + 1 :=
        calc twoAdicVal m
          _ = twoAdicVal (2 * (m / 2)) := by rw [← hEq2]
          _ = twoAdicVal (m / 2) + 1 := twoAdicVal_two_mul (by omega)
      rw [hEq1, twoAdicVal_two_mul (by omega), hRhs]
      rw [ih (m / 2) hHalfGe hHalfLt]
    · have hOdd1 : m % 2 = 1 := by omega
      have hPowEven : 2 ^ (k + 1) % 2 = 0 := by
        rw [Nat.pow_succ]
        omega
      have hOdd2 : (m + 2 ^ (k + 1)) % 2 = 1 := by omega
      rw [twoAdicVal_odd hOdd2, twoAdicVal_odd hOdd1]

theorem threeAdicVal_zero : threeAdicVal 0 = 0 := by
  rw [threeAdicVal]

theorem threeAdicVal_not_dvd {n : Nat} (h : n % 3 ≠ 0) : threeAdicVal n = 0 := by
  cases n with
  | zero => omega
  | succ k =>
    rw [threeAdicVal]
    simp [h]

theorem threeAdicVal_three_mul {n : Nat} (hPos : n > 0) :
    threeAdicVal (3 * n) = threeAdicVal n + 1 := by
  cases n with
  | zero => omega
  | succ k =>
    have hEq : 3 * (k + 1) = (3 * k + 2) + 1 := by omega
    rw [hEq, threeAdicVal]
    have hDiv3 : ((3 * k + 2) + 1) % 3 = 0 := by omega
    have hQuot : ((3 * k + 2) + 1) / 3 = k + 1 := by omega
    simp only [hDiv3, ↓reduceIte, hQuot]
    omega

theorem threeAdicVal_coprime_mul {c : Nat} (hCoprime : c % 3 ≠ 0) (n : Nat) :
    threeAdicVal (c * n) = threeAdicVal n := by
  cases n with
  | zero => rw [Nat.mul_zero]
  | succ k =>
    by_cases hDiv : (k + 1) % 3 = 0
    · have hThirdPos : (k + 1) / 3 > 0 := by omega
      have hMul : c * (k + 1) = 3 * (c * ((k + 1) / 3)) := by
        have hSelf : k + 1 = 3 * ((k + 1) / 3) := by omega
        calc c * (k + 1) = c * (3 * ((k + 1) / 3)) := by rw [← hSelf]
          _ = 3 * (c * ((k + 1) / 3)) := by ac_rfl
      have hSelf : k + 1 = 3 * ((k + 1) / 3) := by omega
      have hCpos : c > 0 := by omega
      have hProdPos : c * ((k + 1) / 3) > 0 := Nat.mul_pos hCpos hThirdPos
      have hRhs : threeAdicVal (k + 1) = threeAdicVal ((k + 1) / 3) + 1 :=
        calc threeAdicVal (k + 1)
          _ = threeAdicVal (3 * ((k + 1) / 3)) := by rw [← hSelf]
          _ = threeAdicVal ((k + 1) / 3) + 1 := threeAdicVal_three_mul hThirdPos
      rw [hMul, threeAdicVal_three_mul hProdPos, hRhs]
      rw [threeAdicVal_coprime_mul hCoprime ((k + 1) / 3)]
    · have hNot1 : (c * (k + 1)) % 3 ≠ 0 := by
        rw [Nat.mul_mod]
        have hc : c % 3 = 1 ∨ c % 3 = 2 := by omega
        have hk : (k + 1) % 3 = 1 ∨ (k + 1) % 3 = 2 := by omega
        rcases hc with h1 | h1 <;> rcases hk with k1 | k1 <;> simp [h1, k1]
      rw [threeAdicVal_not_dvd hNot1, threeAdicVal_not_dvd hDiv]
termination_by n

theorem threeAdicVal_four_mul (n : Nat) :
    threeAdicVal (4 * n) = threeAdicVal n :=
  threeAdicVal_coprime_mul (by decide : 4 % 3 ≠ 0) n

theorem threeAdicVal_pow_three_mul (k : Nat) {n : Nat} (hPos : n > 0) :
    threeAdicVal (3 ^ k * n) = k + threeAdicVal n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hEq : 3 ^ (k + 1) * n = 3 * (3 ^ k * n) := by
      rw [Nat.pow_succ]
      ac_rfl
    have hMulPos : 3 ^ k * n > 0 := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 3)) hPos
    rw [hEq, threeAdicVal_three_mul hMulPos, ih]
    omega

theorem rulerThreeAdic_eq_succ {n : Nat} (hPos : n > 0) :
    rulerThreeAdic n = threeAdicVal n + 1 := by
  unfold rulerThreeAdic
  exact threeAdicVal_three_mul hPos

/-- Self-similarity recursion for the 3-adic ruler `A051064`. -/
theorem rulerThreeAdic_three_mul {n : Nat} (hPos : n > 0) :
    rulerThreeAdic (3 * n) = rulerThreeAdic n + 1 := by
  rw [rulerThreeAdic_eq_succ (by omega : 3 * n > 0),
      threeAdicVal_three_mul hPos,
      rulerThreeAdic_eq_succ hPos]

theorem rulerThreeAdic_three_mul_add_one (n : Nat) :
    rulerThreeAdic (3 * n + 1) = 1 := by
  rw [rulerThreeAdic_eq_succ (by omega : 3 * n + 1 > 0),
      threeAdicVal_not_dvd (by omega : (3 * n + 1) % 3 ≠ 0)]

theorem rulerThreeAdic_three_mul_add_two (n : Nat) :
    rulerThreeAdic (3 * n + 2) = 1 := by
  rw [rulerThreeAdic_eq_succ (by omega : 3 * n + 2 > 0),
      threeAdicVal_not_dvd (by omega : (3 * n + 2) % 3 ≠ 0)]

/-! ## Tim's Dyadic Mirror Construction -/

/-- Start with `[0]`; at each step increment the focus by 1, append it, and mirror the prefix. -/
def mirrorBuild : Nat → List Nat
  | 0 => [0]
  | k + 1 => mirrorBuild k ++ [k + 1] ++ mirrorBuild k

theorem mirrorBuild_length (k : Nat) :
    (mirrorBuild k).length = 2 ^ (k + 1) - 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [mirrorBuild, List.length_append, List.length_singleton, ih]
    have hPowPos : 1 ≤ 2 ^ (k + 1) := Nat.pow_pos (by decide : 0 < 2)
    rw [Nat.pow_succ]
    omega

theorem mirrorBuild_reverse (k : Nat) :
    (mirrorBuild k).reverse = mirrorBuild k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [mirrorBuild, List.reverse_append, List.reverse_singleton, ih, List.append_assoc]

private theorem getD_append_left {xs ys : List Nat} {i : Nat} (h : i < xs.length) :
    (xs ++ ys).getD i 0 = xs.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private theorem getD_append_right {xs ys : List Nat} {i : Nat} (h : xs.length ≤ i) :
    (xs ++ ys).getD i 0 = ys.getD (i - xs.length) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

/-- Every entry of `mirrorBuild k` equals `rulerTwoAdicWithZeros (i + 1) = twoAdicVal (i + 1)`. -/
theorem mirrorBuild_getD_eq_twoAdicVal (k : Nat) :
    ∀ i, i < (mirrorBuild k).length → (mirrorBuild k).getD i 0 = twoAdicVal (i + 1) := by
  induction k with
  | zero =>
    intro i hi
    simp [mirrorBuild] at hi
    subst hi
    exact (twoAdicVal_odd (by decide : 1 % 2 = 1)).symm
  | succ k ih =>
    intro i hi
    have hLen : (mirrorBuild k).length = 2 ^ (k + 1) - 1 := mirrorBuild_length k
    have hPowPos : 1 ≤ 2 ^ (k + 1) := Nat.pow_pos (by decide : 0 < 2)
    have hRewrite : mirrorBuild (k + 1) = mirrorBuild k ++ ([k + 1] ++ mirrorBuild k) := by
      simp [mirrorBuild, List.append_assoc]
    rw [hRewrite]
    by_cases hLeft : i < (mirrorBuild k).length
    · rw [getD_append_left hLeft]
      exact ih i hLeft
    · rw [getD_append_right (Nat.le_of_not_lt hLeft)]
      by_cases hMid : i = (mirrorBuild k).length
      · subst hMid
        simp only [Nat.sub_self]
        change k + 1 = twoAdicVal ((mirrorBuild k).length + 1)
        rw [hLen]
        have hEq : 2 ^ (k + 1) - 1 + 1 = 2 ^ (k + 1) := by omega
        rw [hEq, twoAdicVal_pow_two]
      · have hGt : (mirrorBuild k).length < i := by omega
        let j := i - (mirrorBuild k).length - 1
        have hjLt : j < (mirrorBuild k).length := by
          rw [mirrorBuild_length] at hi
          rw [Nat.pow_succ] at hi
          omega
        have hRight : ([k + 1] ++ mirrorBuild k).getD (i - (mirrorBuild k).length) 0 =
            (mirrorBuild k).getD j 0 := by
          rw [getD_append_right (by simp; omega)]
          rfl
        rw [hRight, ih j hjLt]
        have hShift : i + 1 = (j + 1) + 2 ^ (k + 1) := by omega
        rw [hShift]
        symm
        exact twoAdicVal_add_pow_two (k + 1) (j + 1) (by omega) (by omega)

/-- Stripping all zeros from `mirrorBuild (k + 1)` yields `(mirrorBuild k).map (· + 1)`,
matching `rulerTwoAdic` (OEIS A001511). -/
theorem mirrorBuild_filter_nonzero (k : Nat) :
    (mirrorBuild (k + 1)).filter (· != 0) = (mirrorBuild k).map (· + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    calc (mirrorBuild (k + 2)).filter (· != 0)
      _ = (mirrorBuild (k + 1) ++ [k + 2] ++ mirrorBuild (k + 1)).filter (· != 0) := rfl
      _ = (mirrorBuild (k + 1)).filter (· != 0) ++ ([k + 2]).filter (· != 0) ++
          (mirrorBuild (k + 1)).filter (· != 0) := by
        simp [List.filter_append]
      _ = (mirrorBuild k).map (· + 1) ++ [k + 2] ++ (mirrorBuild k).map (· + 1) := by
        rw [ih]
        simp
      _ = (mirrorBuild k ++ [k + 1] ++ mirrorBuild k).map (· + 1) := by
        simp [List.map_append]
      _ = (mirrorBuild (k + 1)).map (· + 1) := rfl

/-! ## Exact Downward Hop Counts for Short-Shoot and Long-Shoot Chains -/

/-- Number of downward short-shoot chain hops (`r ↦ (3*r+1)/2` while `r % 8 = 7`). -/
def shortShootDownHops (redNode : Nat) : Nat :=
  if h : redNode % 8 = 7 then
    1 + shortShootDownHops (shortShootParentRaw redNode)
  else
    0
termination_by twoAdicVal ((redNode + 1) / 4)
decreasing_by
  have hStep : (shortShootParentRaw redNode + 1) / 4 = 3 * (((redNode + 1) / 4) / 2) := by
    unfold shortShootParentRaw
    omega
  have hEven : (redNode + 1) / 4 = 2 * (((redNode + 1) / 4) / 2) := by omega
  have hHalfPos : ((redNode + 1) / 4) / 2 > 0 := by omega
  have hRhs : twoAdicVal ((redNode + 1) / 4) = twoAdicVal (((redNode + 1) / 4) / 2) + 1 :=
    calc twoAdicVal ((redNode + 1) / 4)
      _ = twoAdicVal (2 * (((redNode + 1) / 4) / 2)) := by rw [← hEven]
      _ = twoAdicVal (((redNode + 1) / 4) / 2) + 1 := twoAdicVal_two_mul hHalfPos
  rw [hStep, twoAdicVal_three_mul, hRhs]
  omega

/-- Exact match: for every red node `4 * m + 3`, its downward short-shoot hop count
equals `twoAdicVal (m + 1) = rulerTwoAdicWithZeros (m + 1)`. -/
theorem shortShootDownHops_eq_twoAdicVal (m : Nat) :
    shortShootDownHops (4 * m + 3) = twoAdicVal (m + 1) := by
  induction hVal : twoAdicVal (m + 1) generalizing m with
  | zero =>
    have hOdd : (m + 1) % 2 = 1 := by
      cases hMod : (m + 1) % 2 with
      | zero =>
        have hHalfPos : (m + 1) / 2 > 0 := by omega
        have hEq : m + 1 = 2 * ((m + 1) / 2) := by omega
        rw [hEq, twoAdicVal_two_mul hHalfPos] at hVal
        omega
      | succ r => omega
    have hNot7 : (4 * m + 3) % 8 ≠ 7 := by omega
    rw [shortShootDownHops]
    simp [hNot7]
  | succ k ih =>
    have hEven : (m + 1) % 2 = 0 := by
      cases hMod : (m + 1) % 2 with
      | zero => rfl
      | succ r =>
        have hOdd : (m + 1) % 2 = 1 := by omega
        rw [twoAdicVal_odd hOdd] at hVal
        omega
    have hMod7 : (4 * m + 3) % 8 = 7 := by omega
    have hNextEq : shortShootParentRaw (4 * m + 3) = 4 * (3 * ((m + 1) / 2) - 1) + 3 := by
      unfold shortShootParentRaw
      omega
    have hHalfPos : (m + 1) / 2 > 0 := by omega
    have hNextIdx : (3 * ((m + 1) / 2) - 1) + 1 = 3 * ((m + 1) / 2) := by omega
    have hNextVal : twoAdicVal ((3 * ((m + 1) / 2) - 1) + 1) = k := by
      rw [hNextIdx, twoAdicVal_three_mul]
      have hEq : m + 1 = 2 * ((m + 1) / 2) := by omega
      rw [hEq, twoAdicVal_two_mul hHalfPos] at hVal
      omega
    rw [shortShootDownHops]
    simp only [hMod7, ↓reduceDIte, hNextEq]
    rw [ih (3 * ((m + 1) / 2) - 1) hNextVal]
    omega

/-- Number of downward long-shoot chain hops (`p ↦ (4*p-1)/3` while `p ≥ 25 ∧ p % 24 = 1`). -/
def longShootDownHops (greenNode : Nat) : Nat :=
  if h : greenNode ≥ 25 ∧ greenNode % 24 = 1 then
    1 + longShootDownHops (longShootRaw greenNode)
  else
    0
termination_by if greenNode ≥ 25 ∧ greenNode % 24 = 1 then threeAdicVal ((greenNode - 1) / 24) + 1 else 0
decreasing_by
  have hGe : greenNode ≥ 25 := h.1
  have hMod : greenNode % 24 = 1 := h.2
  by_cases hNext : longShootRaw greenNode ≥ 25 ∧ longShootRaw greenNode % 24 = 1
  · simp only [hGe, hMod, and_self, ↓reduceIte, hNext]
    have hDiv3 : ((greenNode - 1) / 24) % 3 = 0 := by
      unfold longShootRaw at hNext
      omega
    have hThirdPos : ((greenNode - 1) / 24) / 3 > 0 := by omega
    have hNextIdx : (longShootRaw greenNode - 1) / 24 = 4 * (((greenNode - 1) / 24) / 3) := by
      unfold longShootRaw
      omega
    have hSelf : (greenNode - 1) / 24 = 3 * (((greenNode - 1) / 24) / 3) := by omega
    have hRhs : threeAdicVal ((greenNode - 1) / 24) = threeAdicVal (((greenNode - 1) / 24) / 3) + 1 :=
      calc threeAdicVal ((greenNode - 1) / 24)
        _ = threeAdicVal (3 * (((greenNode - 1) / 24) / 3)) := by rw [← hSelf]
        _ = threeAdicVal (((greenNode - 1) / 24) / 3) + 1 := threeAdicVal_three_mul hThirdPos
    rw [hNextIdx, threeAdicVal_four_mul, hRhs]
    omega
  · simp only [hGe, hMod, and_self, ↓reduceIte, hNext]
    omega

/-- Exact match: for every active green node `24 * m + 1` with `m ≥ 1`,
its downward long-shoot hop count equals `rulerThreeAdic m = threeAdicVal m + 1` (OEIS A051064). -/
theorem longShootDownHops_eq_rulerThreeAdic {m : Nat} (hPos : m ≥ 1) :
    longShootDownHops (24 * m + 1) = rulerThreeAdic m := by
  rw [rulerThreeAdic_eq_succ (by omega : m > 0)]
  induction hVal : threeAdicVal m generalizing m with
  | zero =>
    have hNotDiv : m % 3 ≠ 0 := by
      intro hDiv
      have hThirdPos : m / 3 > 0 := by omega
      have hEq : m = 3 * (m / 3) := by omega
      rw [hEq, threeAdicVal_three_mul hThirdPos] at hVal
      omega
    have hCond : 24 * m + 1 ≥ 25 ∧ (24 * m + 1) % 24 = 1 := by omega
    have hNextNot : ¬ (longShootRaw (24 * m + 1) ≥ 25 ∧ longShootRaw (24 * m + 1) % 24 = 1) := by
      unfold longShootRaw
      omega
    rw [longShootDownHops]
    simp only [hCond, and_self, ↓reduceDIte]
    rw [longShootDownHops]
    simp [hNextNot]
  | succ k ih =>
    have hDiv : m % 3 = 0 := by
      cases hMod : m % 3 with
      | zero => rfl
      | succ r =>
        have hNot : m % 3 ≠ 0 := by omega
        rw [threeAdicVal_not_dvd hNot] at hVal
        omega
    have hCond : 24 * m + 1 ≥ 25 ∧ (24 * m + 1) % 24 = 1 := by omega
    have hNextEq : longShootRaw (24 * m + 1) = 24 * (4 * (m / 3)) + 1 := by
      unfold longShootRaw
      omega
    have hNextVal : threeAdicVal (4 * (m / 3)) = k := by
      rw [threeAdicVal_four_mul]
      have hEq : m = 3 * (m / 3) := by omega
      rw [hEq, threeAdicVal_three_mul (by omega : m / 3 > 0)] at hVal
      omega
    rw [longShootDownHops]
    simp only [hCond, and_self, ↓reduceDIte, hNextEq]
    rw [ih (by omega : 4 * (m / 3) ≥ 1) hNextVal]
    omega

/-! ## Goldie's 4-Adic Backward Green Ruler and Exit Parity Rule -/

/-- Extra backward green steps past the first for a green node `g = 8 * m + 1` (`m ≥ 1`):
each step `g ↦ (3*g+1)/4` stays green iff `g % 32 = 1` (`4 ∣ m`). -/
def longShootBackExtraHops (greenNode : Nat) : Nat :=
  if h : greenNode ≥ 33 ∧ greenNode % 32 = 1 then
    1 + longShootBackExtraHops (longShootParentRaw greenNode)
  else
    0
termination_by greenNode
decreasing_by
  unfold longShootParentRaw
  omega

/-- Total backward green steps from `g = 8 * m + 1` (`m ≥ 1`) until exiting the green column. -/
def longShootBackTotalHops (greenNode : Nat) : Nat :=
  longShootBackExtraHops greenNode + 1

/-- Node reached upon exiting the green column backward via `longShootParentRaw`. -/
def longShootBackExitNode (greenNode : Nat) : Nat :=
  if _h : greenNode ≥ 33 ∧ greenNode % 32 = 1 then
    longShootBackExitNode (longShootParentRaw greenNode)
  else
    longShootParentRaw greenNode
termination_by greenNode
decreasing_by
  unfold longShootParentRaw
  omega

/-- Exact 4-adic backward green ruler: for every green node `8 * m + 1` (`m ≥ 1`),
the extra backward green steps equal `fourAdicVal m = twoAdicVal m / 2`. -/
theorem longShootBackExtraHops_eq_fourAdicVal {m : Nat} (hPos : m ≥ 1) :
    longShootBackExtraHops (8 * m + 1) = fourAdicVal m := by
  unfold fourAdicVal
  induction hVal : twoAdicVal m / 2 generalizing m with
  | zero =>
    have hNotDiv4 : m % 4 ≠ 0 := by
      intro hDiv4
      have hQpos : m / 4 > 0 := by omega
      have hEq : m = 4 * (m / 4) := by omega
      rw [hEq, twoAdicVal_four_mul hQpos] at hVal
      omega
    have hNotCond : ¬ (8 * m + 1 ≥ 33 ∧ (8 * m + 1) % 32 = 1) := by omega
    rw [longShootBackExtraHops]
    simp only [hNotCond, ↓reduceDIte]
  | succ k ih =>
    have hDiv4 : m % 4 = 0 := by
      cases hMod : m % 4 with
      | zero => rfl
      | succ r =>
        cases r with
        | zero =>
          have hOdd : m % 2 = 1 := by omega
          rw [twoAdicVal_odd hOdd] at hVal
          omega
        | succ r2 =>
          cases r2 with
          | zero =>
            have hHalfPos : m / 2 > 0 := by omega
            have hHalfOdd : (m / 2) % 2 = 1 := by omega
            have hEq : m = 2 * (m / 2) := by omega
            rw [hEq, twoAdicVal_two_mul hHalfPos, twoAdicVal_odd hHalfOdd] at hVal
            omega
          | succ r3 =>
            have hOdd : m % 2 = 1 := by omega
            rw [twoAdicVal_odd hOdd] at hVal
            omega
    have hCond : 8 * m + 1 ≥ 33 ∧ (8 * m + 1) % 32 = 1 := by omega
    have hQpos : m / 4 ≥ 1 := by omega
    have hNextEq : longShootParentRaw (8 * m + 1) = 8 * (3 * (m / 4)) + 1 := by
      unfold longShootParentRaw
      omega
    have hNextVal : twoAdicVal (3 * (m / 4)) / 2 = k := by
      rw [twoAdicVal_three_mul]
      have hEq : m = 4 * (m / 4) := by omega
      rw [hEq, twoAdicVal_four_mul (by omega : m / 4 > 0)] at hVal
      omega
    rw [longShootBackExtraHops]
    simp only [hCond, and_self, ↓reduceDIte, hNextEq]
    rw [ih (by omega : 3 * (m / 4) ≥ 1) hNextVal]
    omega

/-- Total backward green steps equal `fourAdicVal m + 1`. -/
theorem longShootBackTotalHops_eq_fourAdicVal_succ {m : Nat} (hPos : m ≥ 1) :
    longShootBackTotalHops (8 * m + 1) = fourAdicVal m + 1 := by
  unfold longShootBackTotalHops
  rw [longShootBackExtraHops_eq_fourAdicVal hPos]

/-- Goldie's backward green exit parity rule:
for every green node `8 * m + 1` (`m ≥ 1`):
- if `twoAdicVal m` is **even**, backward green steps exit to a **Red** node (`3 mod 4`);
- if `twoAdicVal m` is **odd**, backward green steps close at a **Blue seed** (`5 mod 8`). -/
theorem longShootBackExit_parity_rule {m : Nat} (hPos : m ≥ 1) :
    (twoAdicVal m % 2 = 0 → isRedNode (longShootBackExitNode (8 * m + 1))) ∧
    (twoAdicVal m % 2 = 1 → isSeed (longShootBackExitNode (8 * m + 1))) := by
  induction hVal : twoAdicVal m / 2 generalizing m with
  | zero =>
    have hNotDiv4 : m % 4 ≠ 0 := by
      intro hDiv4
      have hQpos : m / 4 > 0 := by omega
      have hEq : m = 4 * (m / 4) := by omega
      rw [hEq, twoAdicVal_four_mul hQpos] at hVal
      omega
    have hNotCond : ¬ (8 * m + 1 ≥ 33 ∧ (8 * m + 1) % 32 = 1) := by omega
    rw [longShootBackExitNode]
    simp only [hNotCond, ↓reduceDIte]
    unfold longShootParentRaw isRedNode isSeed
    constructor
    · intro hEven
      have hOddM : m % 2 = 1 := by
        cases hMod : m % 2 with
        | zero =>
          have hHalfPos : m / 2 > 0 := by omega
          have hHalfOdd : (m / 2) % 2 = 1 := by omega
          have hEq : m = 2 * (m / 2) := by omega
          rw [hEq, twoAdicVal_two_mul hHalfPos, twoAdicVal_odd hHalfOdd] at hEven
          omega
        | succ _ => omega
      omega
    · intro hOdd
      have hMod2 : m % 4 = 2 := by
        cases hMod : m % 2 with
        | zero => omega
        | succ _ =>
          have hOddM : m % 2 = 1 := by omega
          rw [twoAdicVal_odd hOddM] at hOdd
          omega
      omega
  | succ k ih =>
    have hDiv4 : m % 4 = 0 := by
      cases hMod : m % 4 with
      | zero => rfl
      | succ r =>
        cases r with
        | zero =>
          have hOdd : m % 2 = 1 := by omega
          rw [twoAdicVal_odd hOdd] at hVal
          omega
        | succ r2 =>
          cases r2 with
          | zero =>
            have hHalfPos : m / 2 > 0 := by omega
            have hHalfOdd : (m / 2) % 2 = 1 := by omega
            have hEq : m = 2 * (m / 2) := by omega
            rw [hEq, twoAdicVal_two_mul hHalfPos, twoAdicVal_odd hHalfOdd] at hVal
            omega
          | succ r3 =>
            have hOdd : m % 2 = 1 := by omega
            rw [twoAdicVal_odd hOdd] at hVal
            omega
    have hCond : 8 * m + 1 ≥ 33 ∧ (8 * m + 1) % 32 = 1 := by omega
    have hNextEq : longShootParentRaw (8 * m + 1) = 8 * (3 * (m / 4)) + 1 := by
      unfold longShootParentRaw
      omega
    have hEqM : m = 4 * (m / 4) := by omega
    have hValRel : twoAdicVal m = twoAdicVal (3 * (m / 4)) + 2 := by
      rw [twoAdicVal_three_mul]
      calc twoAdicVal m = twoAdicVal (4 * (m / 4)) := by rw [← hEqM]
        _ = twoAdicVal (m / 4) + 2 := twoAdicVal_four_mul (by omega)
    have hNextDiv : twoAdicVal (3 * (m / 4)) / 2 = k := by omega
    rw [longShootBackExitNode]
    simp only [hCond, and_self, ↓reduceDIte, hNextEq]
    have hIH := ih (by omega : 3 * (m / 4) ≥ 1) hNextDiv
    constructor
    · intro hEven
      exact hIH.1 (by omega)
    · intro hOdd
      exact hIH.2 (by omega)

end LeanStructural
