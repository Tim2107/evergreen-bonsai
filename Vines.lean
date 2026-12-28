import Branching
import Rulers

/-!
# Vines: Interaction Table Between Short-Shoot and Long-Shoot Segments

Pure `Nat` formalization of:
- Incoming sites (`seedSite`, `greenSite`, `redSite`) and outgoing sites (`vineSite`, `greenSite`, `redSite`)
- Exact mod-3, mod-12, and mod-24 transition/compatibility rules
- Vine blocking theorem (no forward shoot leaves a multiple of 3)
- Maximal pure short-shoot runs (`4 * 3^s * q - 1`) and the odd/even vine flip
- Maximal pure long-shoot runs (`24 * 3^k * q + 1`) and their exact exit to vine or red
-/

namespace LeanStructural

/-- Incoming site column of an odd node: blue seed (`E`), green (`G`), or red (`R`). -/
inductive IncomingSite where
  | seedSite
  | greenSite
  | redSite
  deriving DecidableEq, Repr

/-- Outgoing site mod 3 of an odd node: vine (`V`), long shoot (`G`), or short shoot (`R`). -/
inductive OutgoingSite where
  | vineSite
  | greenSite
  | redSite
  deriving DecidableEq, Repr

/-- Classify an odd node by its incoming column (mod 8). -/
def classifyIncomingSite (node : Nat) : IncomingSite :=
  if node % 4 = 3 then
    IncomingSite.redSite
  else if node % 8 = 1 then
    IncomingSite.greenSite
  else
    IncomingSite.seedSite

/-- Classify an odd node by its outgoing shoot residue (mod 3). -/
def classifyOutgoingSite (node : Nat) : OutgoingSite :=
  if node % 3 = 0 then
    OutgoingSite.vineSite
  else if node % 3 = 1 then
    OutgoingSite.greenSite
  else
    OutgoingSite.redSite

/-- A vine stops forward shoot extension: no short shoot leaves it. -/
theorem vine_no_shortShoot {node : Nat} (h : isVine node) :
    shortShoot node = none := by
  unfold isVine at h
  unfold shortShoot
  have hNot : ¬ (node % 2 = 1 ∧ node % 3 = 2) := by omega
  simp [hNot]

/-- A vine stops forward shoot extension: no long shoot leaves it. -/
theorem vine_no_longShoot {node : Nat} (h : isVine node) :
    longShoot node = none := by
  unfold isVine at h
  unfold longShoot
  have hNot : ¬ (node % 2 = 1 ∧ node % 3 = 1 ∧ node ≥ 5) := by omega
  simp [hNot]

/-- Exact mod-12 interaction table for every red node (`r % 4 = 3`):
- `r % 12 = 3` → vine (`V`)
- `r % 12 = 7` → enters long shoot (`G`, joint)
- `r % 12 = 11` → continues short shoot (`R`) -/
theorem redNode_exit_table {redNode : Nat} (hRed : isRedNode redNode) :
    (redNode % 12 = 3 ∧ isVine redNode) ∨
    (redNode % 12 = 7 ∧ isLongShootSource redNode) ∨
    (redNode % 12 = 11 ∧ isShortShootSource redNode) := by
  unfold isRedNode at hRed
  unfold isVine isLongShootSource isShortShootSource
  omega

/-- Exact mod-24 interaction table for every green node `g ≥ 9` (`g % 8 = 1`):
- `g % 24 = 9` → vine (`V`)
- `g % 24 = 17` → enters short shoot (`R`, joint)
- `g % 24 = 1` → continues long shoot (`G`) -/
theorem greenNode_exit_table {greenNode : Nat} (hGreen : isGreenNode greenNode) (hGe : greenNode ≥ 9) :
    (greenNode % 24 = 9 ∧ isVine greenNode) ∨
    (greenNode % 24 = 17 ∧ isShortShootSource greenNode) ∨
    (greenNode % 24 = 1 ∧ isLongShootSource greenNode) := by
  unfold isGreenNode at hGreen
  unfold isVine isShortShootSource isLongShootSource
  omega

/-- Iterated raw short-shoot application. -/
def iterateShortShoot : Nat → Nat → Nat
  | 0, node => node
  | steps + 1, node => iterateShortShoot steps (shortShootRaw node)

/-- Iterated raw long-shoot application. -/
def iterateLongShoot : Nat → Nat → Nat
  | 0, node => node
  | steps + 1, node => iterateLongShoot steps (longShootRaw node)

/-- Exact closed form for `steps` consecutive short shoots starting from `a * 3^steps * q - 1`
with `a` even and `a ≥ 2, q ≥ 1`. -/
theorem iterateShortShoot_exact : ∀ (steps a q : Nat),
    a % 2 = 0 → a ≥ 2 → q ≥ 1 →
    iterateShortShoot steps (a * 3 ^ steps * q - 1) = 2 ^ steps * a * q - 1 := by
  intro steps
  induction steps with
  | zero =>
    intro a q _ _ _
    simp [iterateShortShoot]
  | succ s ih =>
    intro a q hEven hA hQ
    have hPowPos : 3 ^ s ≥ 1 := Nat.pow_pos (by decide : 0 < 3)
    have hStep : shortShootRaw (a * 3 ^ (s + 1) * q - 1) = (2 * a) * 3 ^ s * q - 1 := by
      unfold shortShootRaw
      have hMul : a * 3 ^ (s + 1) * q = 3 * (a * 3 ^ s * q) := by
        rw [Nat.pow_succ]
        ac_rfl
      have hPos : a * 3 ^ s * q ≥ 1 := by
        have h1 : a * 3 ^ s ≥ 2 * 1 := Nat.mul_le_mul hA hPowPos
        have h2 : a * 3 ^ s * q ≥ 2 * 1 := Nat.mul_le_mul h1 hQ
        omega
      rw [hMul]
      have hAssoc : 2 * (a * 3 ^ s * q) = 2 * a * 3 ^ s * q := by ac_rfl
      have hArith : 2 * (3 * (a * 3 ^ s * q) - 1) - 1 = 3 * (2 * a * 3 ^ s * q - 1) := by omega
      rw [hArith]
      exact Nat.mul_div_right _ (by decide : 0 < 3)
    simp only [iterateShortShoot, hStep]
    rw [ih (2 * a) q (by omega) (by omega) hQ]
    have hPow : 2 ^ s * (2 * a) * q = 2 ^ (s + 1) * a * q := by
      rw [Nat.pow_succ]
      ac_rfl
    rw [hPow]

/-- Helper: parity of `2 ^ s % 3`. -/
theorem pow_two_mod_three (s : Nat) :
    (s % 2 = 0 → 2 ^ s % 3 = 1) ∧ (s % 2 = 1 → 2 ^ s % 3 = 2) := by
  induction s with
  | zero =>
    constructor <;> intro h <;> omega
  | succ s ih =>
    constructor
    · intro hEven
      have hOdd : s % 2 = 1 := by omega
      have hPrev : 2 ^ s % 3 = 2 := ih.2 hOdd
      rw [Nat.pow_succ]
      omega
    · intro hOdd
      have hEven : s % 2 = 0 := by omega
      have hPrev : 2 ^ s % 3 = 1 := ih.1 hEven
      rw [Nat.pow_succ]
      omega

/-- Odd/even vine flip for maximal pure short-shoot runs `4 * 3^s * q - 1`:
- When `q % 3 = 1`: even `s` lands on a vine (`V`), odd `s` exits to a long shoot (`G`). -/
theorem shortShootRun_vine_flip_mod1 (s q : Nat) (hQ : q ≥ 1) (hMod : q % 3 = 1) :
    let endpoint := iterateShortShoot s (4 * 3 ^ s * q - 1)
    (s % 2 = 0 → isVine endpoint) ∧
    (s % 2 = 1 → isLongShootSource endpoint) := by
  have hEnd : iterateShortShoot s (4 * 3 ^ s * q - 1) = 2 ^ s * 4 * q - 1 :=
    iterateShortShoot_exact s 4 q (by decide) (by decide) hQ
  have hPowPos : 2 ^ s ≥ 1 := Nat.pow_pos (by decide : 0 < 2)
  have hGe4 : 2 ^ s * 4 * q ≥ 4 := by
    have h1 : 2 ^ s * 4 ≥ 1 * 4 := Nat.mul_le_mul_right 4 hPowPos
    have h2 : 2 ^ s * 4 * q ≥ 4 * 1 := Nat.mul_le_mul h1 hQ
    omega
  have hMod3 := pow_two_mod_three s
  have hEvenProd : (2 ^ s * 4 * q) % 2 = 0 := by
    have hMul2 : 2 ^ s * 4 * q = 2 * (2 ^ s * 2 * q) := by
      have h4 : 4 = 2 * 2 := rfl
      calc 2 ^ s * 4 * q = 2 ^ s * (2 * 2) * q := by rw [h4]
        _ = 2 * (2 ^ s * 2 * q) := by ac_rfl
    rw [hMul2]
    omega
  dsimp only
  rw [hEnd]
  constructor
  · intro hEven
    have hP : 2 ^ s % 3 = 1 := hMod3.1 hEven
    unfold isVine
    have hModProd : (2 ^ s * 4 * q) % 3 = 1 := by
      have h1 : (2 ^ s * 4) % 3 = ((2 ^ s % 3) * (4 % 3)) % 3 := Nat.mul_mod _ _ 3
      have h2 : (2 ^ s * 4 * q) % 3 = (((2 ^ s * 4) % 3) * (q % 3)) % 3 := Nat.mul_mod _ _ 3
      rw [h2, h1, hP, hMod]
    omega
  · intro hOdd
    have hP : 2 ^ s % 3 = 2 := hMod3.2 hOdd
    have hPow2 : 2 ^ s ≥ 2 := by
      cases s with
      | zero => omega
      | succ k =>
        rw [Nat.pow_succ]
        have hk : 2 ^ k ≥ 1 := Nat.pow_pos (by decide : 0 < 2)
        omega
    have hGe8 : 2 ^ s * 4 * q ≥ 8 := by
      have h1 : 2 ^ s * 4 ≥ 2 * 4 := Nat.mul_le_mul_right 4 hPow2
      have h2 : 2 ^ s * 4 * q ≥ 8 * 1 := Nat.mul_le_mul h1 hQ
      omega
    unfold isLongShootSource
    have hModProd : (2 ^ s * 4 * q) % 3 = 2 := by
      have h1 : (2 ^ s * 4) % 3 = ((2 ^ s % 3) * (4 % 3)) % 3 := Nat.mul_mod _ _ 3
      have h2 : (2 ^ s * 4 * q) % 3 = (((2 ^ s * 4) % 3) * (q % 3)) % 3 := Nat.mul_mod _ _ 3
      rw [h2, h1, hP, hMod]
    omega

/-- Exact closed form for `k` consecutive long shoots starting from `24 * 3^k * q + 1`. -/
theorem iterateLongShoot_exact : ∀ (k q : Nat),
    iterateLongShoot k (24 * 3 ^ k * q + 1) = 24 * 4 ^ k * q + 1 := by
  intro k
  induction k with
  | zero =>
    intro q
    simp [iterateLongShoot]
  | succ k ih =>
    intro q
    have hStep : longShootRaw (24 * 3 ^ (k + 1) * q + 1) = 24 * 3 ^ k * (4 * q) + 1 := by
      unfold longShootRaw
      have hMul : 4 * (24 * 3 ^ (k + 1) * q + 1) - 1 = 3 * (24 * 3 ^ k * (4 * q) + 1) := by
        have hEq : 4 * (24 * 3 ^ (k + 1) * q) = 3 * (24 * 3 ^ k * (4 * q)) := by
          rw [Nat.pow_succ]
          ac_rfl
        omega
      rw [hMul]
      exact Nat.mul_div_right _ (by decide : 0 < 3)
    simp only [iterateLongShoot, hStep]
    rw [ih (4 * q)]
    have hPow : 24 * 4 ^ k * (4 * q) = 24 * 4 ^ (k + 1) * q := by
      rw [Nat.pow_succ]
      ac_rfl
    rw [hPow]

/-- Helper: `4 ^ k % 3 = 1` for all `k`. -/
theorem pow_four_mod_three (k : Nat) : 4 ^ k % 3 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]

/-- Exit rule for a maximal pure long-shoot run `24 * 3^k * q + 1` after its final `k + 1`-th step:
- If `q % 3 = 1`, it exits to a vine (`V`).
- If `q % 3 = 2`, it exits to a short-shoot source (`R`, joint). -/
theorem longShootRun_exit_rule (k q : Nat) :
    let endpoint := iterateLongShoot (k + 1) (24 * 3 ^ k * q + 1)
    (q % 3 = 1 → isVine endpoint) ∧
    (q % 3 = 2 → isShortShootSource endpoint) := by
  have hIter : iterateLongShoot (k + 1) (24 * 3 ^ k * q + 1) = 32 * 4 ^ k * q + 1 := by
    have hSplit : ∀ n x, iterateLongShoot (n + 1) x = longShootRaw (iterateLongShoot n x) := by
      intro n
      induction n with
      | zero => intro x; rfl
      | succ n ih =>
        intro x
        simp only [iterateLongShoot]
        exact ih (longShootRaw x)
    rw [hSplit k, iterateLongShoot_exact k q]
    unfold longShootRaw
    have hEq : 4 * (24 * 4 ^ k * q) = 3 * (32 * 4 ^ k * q) := by
      calc 4 * (24 * 4 ^ k * q) = (4 * 24) * (4 ^ k * q) := by ac_rfl
        _ = (3 * 32) * (4 ^ k * q) := rfl
        _ = 3 * (32 * 4 ^ k * q) := by ac_rfl
    have hArith : 4 * (24 * 4 ^ k * q + 1) - 1 = 3 * (32 * 4 ^ k * q + 1) := by omega
    rw [hArith]
    exact Nat.mul_div_right _ (by decide : 0 < 3)
  have hP4 : 4 ^ k % 3 = 1 := pow_four_mod_three k
  have hEvenProd : (32 * 4 ^ k * q) % 2 = 0 := by
    have hEq : 32 * 4 ^ k * q = 2 * (16 * 4 ^ k * q) := by
      have h32 : 32 = 2 * 16 := rfl
      calc 32 * 4 ^ k * q = (2 * 16) * 4 ^ k * q := by rw [h32]
        _ = 2 * (16 * 4 ^ k * q) := by ac_rfl
    rw [hEq]
    omega
  dsimp only
  rw [hIter]
  constructor
  · intro hQ1
    unfold isVine
    have hModProd : (32 * 4 ^ k * q) % 3 = 2 := by
      have h1 : (32 * 4 ^ k) % 3 = ((32 % 3) * (4 ^ k % 3)) % 3 := Nat.mul_mod _ _ 3
      have h2 : (32 * 4 ^ k * q) % 3 = (((32 * 4 ^ k) % 3) * (q % 3)) % 3 := Nat.mul_mod _ _ 3
      rw [h2, h1, hP4, hQ1]
    omega
  · intro hQ2
    unfold isShortShootSource
    have hModProd : (32 * 4 ^ k * q) % 3 = 1 := by
      have h1 : (32 * 4 ^ k) % 3 = ((32 % 3) * (4 ^ k % 3)) % 3 := Nat.mul_mod _ _ 3
      have h2 : (32 * 4 ^ k * q) % 3 = (((32 * 4 ^ k) % 3) * (q % 3)) % 3 := Nat.mul_mod _ _ 3
      rw [h2, h1, hP4, hQ2]
    omega

end LeanStructural
