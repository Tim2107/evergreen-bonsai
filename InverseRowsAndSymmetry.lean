import Branching
import Rows877Returns

/-!
# InverseRowsAndSymmetry

Pure `Nat` formalization (0 sorry, standard axioms only).

Formalizes two structural topics on the odd-node branching tree:

1. **Marked-bearer whorl partition and local-comparison obstructions:**
   - Iterated planting `x ↦ 4 * x + 1` sends every odd number to a unique first
     marked bearer `139 + 486 * j` within at most `242` plantings (period `243`).
   - For the trunk `1`, the first marked bearer occurs after `57` plantings, with
     reduced value `2 ^ 115`, and explicit inverse paths reach row `1` (`625`)
     and row `2` (`1111`).
   - Six infinite families connect strictly smaller starting nodes into each of
     the six mod-`48` local-minimum families (`7, 15, 27, 31, 39, 43`).
   - **Radius-`D` obstruction:** for any `D ≥ 1` and any odd `m` with
     `3 ^ D ∣ m` and `2 ^ (D + 2) ∣ m + 1`, every valid path going up `a ≤ D`
     short-shoot parent steps and then down `b ≤ D` shoot steps (with any number
     of plantings) ends at a value `y ≥ m`.
   - **All-red limbs from the trunk:** for every `D ≥ 1`, any planting depth `n`
     from `1` satisfying `2 ^ (D + 1) * (P^n(1) + 1) ≡ 3 ^ (D + 1) (mod 3 ^ (2 * D + 1))`
     takes `D + 1` consecutive short shoots to a vine inside the radius-`D`
     obstruction family. Exact depth families are proved for `D = 1, 2, 3, 4`.

2. **Collar-vs-vine planting symmetry on pure limbs:**
   - Short-shoot (red) segments preserve `2 * x + 1`; long-shoot (green)
     segments preserve `2 * x - 1`.
   - On any limb ending with collar `c` (the last bearer taking a long shoot),
     green-to-red joint `j = longShootRaw c`, and `r ≥ 0` short shoots to vine
     `v` (including `r = 0`, the neck case), planting at the collar and taking
     `r + 1` short shoots lands on `2 * v + 1`, while planting at the vine
     gives `4 * v + 1 = 2 * (2 * v + 1) - 1`.
   - If `v = 3 ^ k * u` with `k ≥ 1` and `3 ∤ u`, both `4 * v + 1` and
     `2 * v + 1` execute exactly `k` consecutive long shoots maintaining
     `left = 2 * right - 1`, and at step `k` **exactly one** terminates in a
     vine while the other reaches a short-shoot (red) joint.
-/

namespace LeanStructural

/-! ## Section 1: Iterated planting and marked-bearer partition (period 243) -/

/-- Iterated planting `P^n(x)` where `P(x) = 4 * x + 1`. -/
def plantingIter : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => sprout (plantingIter n x)

theorem plantingIter_zero (x : Nat) : plantingIter 0 x = x := rfl

theorem plantingIter_succ (n x : Nat) :
    plantingIter (n + 1) x = 4 * plantingIter n x + 1 := rfl

/-- Closed-form identity: `3 * P^n(x) + 1 = 4 ^ n * (3 * x + 1)`. -/
theorem plantingIter_formula (n x : Nat) :
    3 * plantingIter n x + 1 = 4 ^ n * (3 * x + 1) := by
  induction n with
  | zero => simp [plantingIter]
  | succ k ih =>
    rw [plantingIter_succ, Nat.pow_succ]
    have h1 : 3 * (4 * plantingIter k x + 1) + 1 = 4 * (3 * plantingIter k x + 1) := by omega
    rw [h1, ih]
    rw [← Nat.mul_assoc, Nat.mul_comm 4 (4 ^ k), Nat.mul_assoc]

/-- Closed-form identity from the trunk `1`: `3 * P^n(1) + 1 = 4 ^ (n + 1)`. -/
theorem plantingIter_one_formula (n : Nat) :
    3 * plantingIter n 1 + 1 = 4 ^ (n + 1) := by
  have h := plantingIter_formula n 1
  rw [show 3 * 1 + 1 = 4 by rfl, Nat.pow_succ] at *
  exact h

/-- Planting preserves oddness. -/
theorem plantingIter_odd (n x : Nat) (hx : x % 2 = 1) :
    plantingIter n x % 2 = 1 := by
  induction n with
  | zero => exact hx
  | succ k _ =>
    rw [plantingIter_succ]
    omega

/-- Helper: `4 ^ s = 2 ^ (2 * s)`. -/
theorem four_pow_eq_two_pow_two_mul (s : Nat) : 4 ^ s = 2 ^ (2 * s) := by
  induction s with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, ih, show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
        Nat.pow_succ, Nat.pow_succ]
    omega

/-- `P^s(x) ≡ 139 (mod 486)` iff `2 ^ (2 * s) * ((3 * x + 1) / 2) ≡ 209 (mod 729)`. -/
theorem plantingIter_marked_iff (s x : Nat) (hx : x % 2 = 1) :
    plantingIter s x % 486 = 139 ↔
      (2 ^ (2 * s) * ((3 * x + 1) / 2)) % 729 = 209 := by
  have hform := plantingIter_formula s x
  have h2u : 2 * ((3 * x + 1) / 2) = 3 * x + 1 := by omega
  have hpow : 4 ^ s = 2 ^ (2 * s) := four_pow_eq_two_pow_two_mul s
  have hmul : 3 * plantingIter s x + 1 = 2 * (2 ^ (2 * s) * ((3 * x + 1) / 2)) := by
    calc 3 * plantingIter s x + 1
        = 4 ^ s * (3 * x + 1) := hform
      _ = 2 ^ (2 * s) * (2 * ((3 * x + 1) / 2)) := by rw [hpow, h2u]
      _ = 2 * (2 ^ (2 * s) * ((3 * x + 1) / 2)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ (2 * s)) 2, Nat.mul_assoc]
  constructor
  · intro h; omega
  · intro h; omega

/-- Helper: `2 ^ n % 3 = 1` for even `n` and `2` for odd `n`. -/
theorem two_pow_mod_three (n : Nat) :
    2 ^ n % 3 = if n % 2 = 0 then 1 else 2 := by
  induction n with
  | zero => decide
  | succ m ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]
    by_cases hm : m % 2 = 0
    · have h1 : (m + 1) % 2 ≠ 0 := by omega
      simp [hm, h1]
    · have h1 : (m + 1) % 2 = 0 := by omega
      simp [hm, h1]

/-- **Complete whorl partition (period 243):** Every odd number reaches a unique
    first marked bearer `139 + 486 * j` within at most `242` plantings. -/
theorem planting_hits_marked_bearer_unique (x : Nat) (hx : x % 2 = 1) :
    ∃ s, s < 243 ∧ plantingIter s x % 486 = 139 ∧
      ∀ t, t < 243 → plantingIter t x % 486 = 139 → t = s := by
  let u := (3 * x + 1) / 2
  have hu_ge : u ≥ 1 := by omega
  have hu_mod3 : u % 3 = 2 := by omega
  have hu_ndiv3 : u % 3 ≠ 0 := by omega
  obtain ⟨k, hk_lt, hk_hit_all, hk_uniq⟩ :=
    doubling_chain_hits_reduced_every_486 hu_ge hu_ndiv3
  have hk_red : IsReducedRow (2 ^ k * u) := by
    have h0 := hk_hit_all 0
    simpa using h0
  have hk_hit : (2 ^ k * u) % 729 = 209 := ((isReducedRow_iff _).1 hk_red).2
  have hk_even : k % 2 = 0 := by
    have hmod3 : (2 ^ k * u) % 3 = 2 := by
      have h1 : (2 ^ k * u) % 729 % 3 = 209 % 3 := by rw [hk_hit]
      omega
    have hstep : (2 ^ k * u) % 3 = ((2 ^ k % 3) * (u % 3)) % 3 := Nat.mul_mod _ _ 3
    rw [hstep, two_pow_mod_three k, hu_mod3] at hmod3
    by_cases he : k % 2 = 0
    · exact he
    · simp [he] at hmod3
  refine ⟨k / 2, by omega, ?_, ?_⟩
  · rw [plantingIter_marked_iff (k / 2) x hx]
    have h2k : 2 * (k / 2) = k := by omega
    rw [h2k]
    exact hk_hit
  · intro t ht hhit
    rw [plantingIter_marked_iff t x hx] at hhit
    have hge209 : 2 ^ (2 * t) * u ≥ 209 := by
      have hml := Nat.mod_le (2 ^ (2 * t) * u) 729
      change (2 ^ (2 * t) * u) % 729 = 209 at hhit
      omega
    have hred : IsReducedRow (2 ^ (2 * t) * u) := (isReducedRow_iff _).2 ⟨hge209, hhit⟩
    have h2t : 2 * t = k := hk_uniq (2 * t) (by omega) hred
    omega

/-- Lifting-the-exponent step for base `4` modulo powers of `3`:
    `4 ^ (3 ^ k) = 1 + 3 ^ (k + 1) * q` with `q % 3 = 1`. -/
theorem four_pow_three_pow_mod (k : Nat) :
    ∃ q, 4 ^ (3 ^ k) = 1 + 3 ^ (k + 1) * q ∧ q % 3 = 1 := by
  induction k with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ j ih =>
    obtain ⟨q, hq, hq3⟩ := ih
    have hcube : 4 ^ (3 ^ (j + 1)) = (4 ^ (3 ^ j)) ^ 3 := by
      rw [Nat.pow_succ, Nat.pow_mul]
    rw [hcube, hq]
    let s := 3 ^ (j + 1)
    have hs_div : 3 ∣ s := by
      refine ⟨3 ^ j, ?_⟩
      show 3 ^ (j + 1) = 3 * 3 ^ j
      rw [Nat.pow_succ, Nat.mul_comm]
    obtain ⟨r, hr⟩ := hs_div
    refine ⟨q + s * (q * q) + r * s * (q * q * q), ?_, ?_⟩
    · have h3s : 3 ^ (j + 2) = 3 * s := by
        show 3 ^ (j + 2) = 3 * 3 ^ (j + 1)
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [h3s]
      have hsq_sq : s * q * (s * q) = s * s * (q * q) := by
        calc s * q * (s * q)
            = s * (q * (s * q)) := Nat.mul_assoc _ _ _
          _ = s * (s * (q * q)) := by rw [Nat.mul_left_comm q s q]
          _ = s * s * (q * q) := (Nat.mul_assoc _ _ _).symm
      have hsq : (1 + s * q) * (1 + s * q) = 1 + 2 * (s * q) + s * s * (q * q) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one, hsq_sq]
        omega
      have hexp : (1 + s * q) ^ 3 =
          1 + 3 * s * q + 3 * (s * s) * (q * q) + s * s * s * (q * q * q) := by
        have hpow3 : (1 + s * q) ^ 3 = (1 + s * q) * (1 + s * q) * (1 + s * q) := by
          simp [Nat.pow_succ]
        rw [hpow3, hsq, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add,
            Nat.one_mul, Nat.mul_one]
        have ha : 2 * (s * q) * (s * q) = 2 * (s * s * (q * q)) := by
          rw [Nat.mul_assoc, hsq_sq]
        have hb : s * s * (q * q) * (s * q) = s * s * s * (q * q * q) := by
          calc s * s * (q * q) * (s * q)
              = s * s * (q * q * (s * q)) := Nat.mul_assoc _ _ _
            _ = s * s * (s * (q * q * q)) := by rw [Nat.mul_left_comm (q * q) s q]
            _ = s * s * s * (q * q * q) := (Nat.mul_assoc _ _ _).symm
        have hc : 3 * s * q = 3 * (s * q) := Nat.mul_assoc 3 s q
        have hd : 3 * (s * s) * (q * q) = 3 * (s * s * (q * q)) := Nat.mul_assoc 3 (s * s) (q * q)
        omega
      rw [hexp]
      have hterm1 : 3 * s * (s * (q * q)) = 3 * (s * s) * (q * q) := by
        calc 3 * s * (s * (q * q))
            = 3 * (s * (s * (q * q))) := Nat.mul_assoc _ _ _
          _ = 3 * (s * s * (q * q)) := by rw [Nat.mul_assoc s s]
          _ = 3 * (s * s) * (q * q) := (Nat.mul_assoc 3 (s * s) _).symm
      have hterm2 : 3 * s * (r * s * (q * q * q)) = s * s * s * (q * q * q) := by
        have h3r : 3 * r = s := hr.symm
        calc 3 * s * (r * s * (q * q * q))
            = 3 * s * (r * (s * (q * q * q))) := by rw [Nat.mul_assoc r s]
          _ = 3 * (s * (r * (s * (q * q * q)))) := Nat.mul_assoc _ _ _
          _ = 3 * (r * (s * (s * (q * q * q)))) := by rw [Nat.mul_left_comm s r]
          _ = (3 * r) * (s * (s * (q * q * q))) := (Nat.mul_assoc 3 r _).symm
          _ = s * (s * (s * (q * q * q))) := by rw [h3r]
          _ = s * s * s * (q * q * q) := by
              rw [← Nat.mul_assoc s s, ← Nat.mul_assoc (s * s) s]
      rw [Nat.mul_add, Nat.mul_add, hterm1, hterm2]
      omega
    · have hs3 : s % 3 = 0 := by rw [hr]; omega
      have h1 : (s * (q * q)) % 3 = 0 := by rw [Nat.mul_mod, hs3]; simp
      have h2 : (r * s * (q * q * q)) % 3 = 0 := by
        rw [Nat.mul_mod, Nat.mul_mod r s, hs3]; simp
      omega

/-- Exact period of `4` modulo `3 ^ (k + 1)`: `4 ^ (3 ^ k) % 3 ^ (k + 1) = 1`. -/
theorem four_pow_period_mod_three_pow (k : Nat) :
    4 ^ (3 ^ k) % 3 ^ (k + 1) = 1 := by
  obtain ⟨q, hq, _⟩ := four_pow_three_pow_mod k
  rw [hq]
  have hgt : 3 ^ (k + 1) > 1 := by
    have : 3 ^ 1 ≤ 3 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  rw [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
  exact Nat.mod_eq_of_lt hgt

/-- Periodicity of marked-bearer hits: `P^(s + 243)(x) ≡ P^s(x) (mod 486)`. -/
theorem plantingIter_period_243 (s x : Nat) (hx : x % 2 = 1) :
    plantingIter (s + 243) x % 486 = plantingIter s x % 486 := by
  have h1 := plantingIter_formula (s + 243) x
  have h2 := plantingIter_formula s x
  have h486 : 4 ^ 243 % 729 = 1 := four_pow_period_mod_three_pow 5
  have hpow : 4 ^ (s + 243) = 4 ^ s * 4 ^ 243 := Nat.pow_add 4 s 243
  have h2u : 2 * ((3 * x + 1) / 2) = 3 * x + 1 := by omega
  have h3 : (3 * plantingIter (s + 243) x + 1) % 1458 = (3 * plantingIter s x + 1) % 1458 := by
    rw [h1, h2, hpow, ← h2u]
    have hrearr1 : 4 ^ s * 4 ^ 243 * (2 * ((3 * x + 1) / 2)) =
        2 * (4 ^ 243 * (4 ^ s * ((3 * x + 1) / 2))) := by
      calc 4 ^ s * 4 ^ 243 * (2 * ((3 * x + 1) / 2))
          = 4 ^ 243 * 4 ^ s * (2 * ((3 * x + 1) / 2)) := by rw [Nat.mul_comm (4 ^ s) (4 ^ 243)]
        _ = 4 ^ 243 * (4 ^ s * (2 * ((3 * x + 1) / 2))) := by rw [Nat.mul_assoc]
        _ = 4 ^ 243 * (2 * (4 ^ s * ((3 * x + 1) / 2))) := by
            rw [Nat.mul_left_comm (4 ^ s) 2]
        _ = 2 * (4 ^ 243 * (4 ^ s * ((3 * x + 1) / 2))) := by
            rw [Nat.mul_left_comm (4 ^ 243) 2]
    have hrearr2 : 4 ^ s * (2 * ((3 * x + 1) / 2)) = 2 * (4 ^ s * ((3 * x + 1) / 2)) := by
      rw [Nat.mul_left_comm (4 ^ s) 2]
    rw [hrearr1, hrearr2]
    have h729 : (4 ^ 243 * (4 ^ s * ((3 * x + 1) / 2))) % 729 =
        (4 ^ s * ((3 * x + 1) / 2)) % 729 := by
      rw [Nat.mul_mod, h486, Nat.one_mul, Nat.mod_mod]
    omega
  omega

/-- Trunk `1` reaches its first marked bearer after `57` plantings, with reduced
    value `2 ^ 115`. -/
theorem trunk_first_marked_bearer :
    plantingIter 57 1 % 486 = 139 ∧
    (3 * plantingIter 57 1 + 1) / 2 = 2 ^ 115 ∧
    (∀ t, t < 243 → plantingIter t 1 % 486 = 139 → t = 57) := by
  have h57_mod : (2 ^ (2 * 57) * ((3 * 1 + 1) / 2)) % 729 = 209 := by
    have h1 : (3 * 1 + 1) / 2 = 2 := rfl
    rw [h1, show 2 ^ (2 * 57) * 2 = 2 ^ 115 by rw [← Nat.pow_succ]]
  have hhit : plantingIter 57 1 % 486 = 139 :=
    (plantingIter_marked_iff 57 1 (by decide)).2 h57_mod
  have hred : (3 * plantingIter 57 1 + 1) / 2 = 2 ^ 115 := by
    have hf := plantingIter_one_formula 57
    rw [four_pow_eq_two_pow_two_mul] at hf
    have h2 : 2 ^ (2 * 58) = 2 * 2 ^ 115 := by
      rw [show 2 * 58 = 115 + 1 by rfl, Nat.pow_succ, Nat.mul_comm]
    omega
  refine ⟨hhit, hred, ?_⟩
  obtain ⟨s, _, _, hs_uniq⟩ := planting_hits_marked_bearer_unique 1 (by decide)
  have h57_eq : 57 = s := hs_uniq 57 (by omega) hhit
  intro t ht hthit
  rw [hs_uniq t ht hthit, ← h57_eq]

/-- Row 7 whorl group `55, 221, 885, 3541` and its first-child connections. -/
theorem row7_whorl_children :
    sprout 55 = 221 ∧ sprout 221 = 885 ∧ sprout 885 = 3541 ∧
    3541 = rows877Bearer 7 ∧
    longShootRaw 55 = 73 ∧ shortShootRaw 221 = 147 ∧
    isVine 885 ∧ longShootRaw 3541 = 4721 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨by decide, by decide⟩, rfl⟩

/-- Explicit inverse path from trunk `1` to row 1 (`625`) and on to row 2 (`1111`). -/
theorem trunk_to_row1_and_row2_path :
    sprout 1 = 5 ∧ shortShootRaw 5 = 3 ∧ sprout 3 = 13 ∧
    longShootRaw 13 = 17 ∧ shortShootRaw 17 = 11 ∧ shortShootRaw 11 = 7 ∧
    sprout 7 = 29 ∧ sprout 29 = 117 ∧ sprout 117 = 469 ∧
    longShootRaw 469 = 625 ∧ 625 = rows877Bearer 1 ∧
    sprout 625 = 2501 ∧ shortShootRaw 2501 = 1667 ∧
    shortShootRaw 1667 = 1111 ∧ 1111 = rows877Bearer 2 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 2: Six infinite subfamilies connecting into the six mod-48 families -/

/-- Valid downward move on odd nodes: planting (`P`), short shoot (`R`), or long shoot (`G`). -/
inductive DownMove where
  | plant
  | short
  | long
  deriving DecidableEq, Repr

/-- Exact checked validity of one downward move `x -> y`. -/
def ValidDownStep : DownMove → Nat → Nat → Prop
  | .plant, x, y => y = sprout x
  | .short, x, y => x % 2 = 1 ∧ x % 3 = 2 ∧ y = shortShootRaw x
  | .long, x, y => x % 2 = 1 ∧ x % 3 = 1 ∧ x ≥ 5 ∧ y = longShootRaw x

/-- Valid sequence of downward moves from `x` to `y`. -/
inductive ValidDownPath : List DownMove → Nat → Nat → Prop where
  | nil (x : Nat) : ValidDownPath [] x x
  | cons {mv : DownMove} {rest : List DownMove} {x y z : Nat} :
      ValidDownStep mv x y → ValidDownPath rest y z → ValidDownPath (mv :: rest) x z

theorem ValidDownPath.append {p1 p2 : List DownMove} {x y z : Nat}
    (h1 : ValidDownPath p1 x y) (h2 : ValidDownPath p2 y z) :
    ValidDownPath (p1 ++ p2) x z := by
  induction h1 with
  | nil _ => exact h2
  | cons hs _ ih => exact .cons hs (ih h2)

/-- Mod 48 = 7 subfamily: `3 + 162 k —(P, G, R, R)→ 7 + 384 k`, strictly smaller start. -/
theorem subfamily_mod48_7 (k : Nat) :
    3 + 162 * k < 7 + 384 * k ∧
    (7 + 384 * k) % 48 = 7 ∧
    ValidDownPath [.plant, .long, .short, .short] (3 + 162 * k) (7 + 384 * k) := by
  refine ⟨by omega, by omega, ?_⟩
  refine .cons (y := 13 + 648 * k) (by unfold ValidDownStep sprout; omega) ?_
  refine .cons (y := 17 + 864 * k) (by unfold ValidDownStep longShootRaw; omega) ?_
  refine .cons (y := 11 + 576 * k) (by unfold ValidDownStep shortShootRaw; omega) ?_
  refine .cons (y := 7 + 384 * k) (by unfold ValidDownStep shortShootRaw; omega) ?_
  exact .nil _

/-- Mod 48 = 15 subfamily: `13 + 162 k —(P, R, R, R)→ 15 + 192 k`, strictly smaller start. -/
theorem subfamily_mod48_15 (k : Nat) :
    13 + 162 * k < 15 + 192 * k ∧
    (15 + 192 * k) % 48 = 15 ∧
    ValidDownPath [.plant, .short, .short, .short] (13 + 162 * k) (15 + 192 * k) := by
  refine ⟨by omega, by omega, ?_⟩
  refine .cons (y := 53 + 648 * k) (by unfold ValidDownStep sprout; omega) ?_
  refine .cons (y := 35 + 432 * k) (by unfold ValidDownStep shortShootRaw; omega) ?_
  refine .cons (y := 23 + 288 * k) (by unfold ValidDownStep shortShootRaw; omega) ?_
  refine .cons (y := 15 + 192 * k) (by unfold ValidDownStep shortShootRaw; omega) ?_
  exact .nil _

/-- Mod 48 = 27 subfamily: `21 + 54 k —(P, G, R)→ 75 + 192 k`, strictly smaller start. -/
theorem subfamily_mod48_27 (k : Nat) :
    21 + 54 * k < 75 + 192 * k ∧
    (75 + 192 * k) % 48 = 27 ∧
    ValidDownPath [.plant, .long, .short] (21 + 54 * k) (75 + 192 * k) := by
  refine ⟨by omega, by omega, ?_⟩
  refine .cons (y := 85 + 216 * k) (by unfold ValidDownStep sprout; omega) ?_
  refine .cons (y := 113 + 288 * k) (by unfold ValidDownStep longShootRaw; omega) ?_
  refine .cons (y := 75 + 192 * k) (by unfold ValidDownStep shortShootRaw; omega) ?_
  exact .nil _

/-- Mod 48 = 31 subfamily: `67 + 162 k —(P, R, R, R)→ 79 + 192 k`, strictly smaller start. -/
theorem subfamily_mod48_31 (k : Nat) :
    67 + 162 * k < 79 + 192 * k ∧
    (79 + 192 * k) % 48 = 31 ∧
    ValidDownPath [.plant, .short, .short, .short] (67 + 162 * k) (79 + 192 * k) := by
  refine ⟨by omega, by omega, ?_⟩
  refine .cons (y := 269 + 648 * k) (by unfold ValidDownStep sprout; omega) ?_
  refine .cons (y := 179 + 432 * k) (by unfold ValidDownStep shortShootRaw; omega) ?_
  refine .cons (y := 119 + 288 * k) (by unfold ValidDownStep shortShootRaw; omega) ?_
  refine .cons (y := 79 + 192 * k) (by unfold ValidDownStep shortShootRaw; omega) ?_
  exact .nil _

/-- Mod 48 = 39 subfamily: `25 + 486 k —(P, R, G, R, R)→ 39 + 768 k`, strictly smaller start. -/
theorem subfamily_mod48_39 (k : Nat) :
    25 + 486 * k < 39 + 768 * k ∧
    (39 + 768 * k) % 48 = 39 ∧
    ValidDownPath [.plant, .short, .long, .short, .short] (25 + 486 * k) (39 + 768 * k) := by
  refine ⟨by omega, by omega, ?_⟩
  refine .cons (y := 101 + 1944 * k) (by unfold ValidDownStep sprout; omega) ?_
  refine .cons (y := 67 + 1296 * k) (by unfold ValidDownStep shortShootRaw; omega) ?_
  refine .cons (y := 89 + 1728 * k) (by unfold ValidDownStep longShootRaw; omega) ?_
  refine .cons (y := 59 + 1152 * k) (by unfold ValidDownStep shortShootRaw; omega) ?_
  refine .cons (y := 39 + 768 * k) (by unfold ValidDownStep shortShootRaw; omega) ?_
  exact .nil _

/-- Mod 48 = 43 subfamily: `37 + 162 k —(G, G, R)→ 43 + 192 k`, strictly smaller start. -/
theorem subfamily_mod48_43 (k : Nat) :
    37 + 162 * k < 43 + 192 * k ∧
    (43 + 192 * k) % 48 = 43 ∧
    ValidDownPath [.long, .long, .short] (37 + 162 * k) (43 + 192 * k) := by
  refine ⟨by omega, by omega, ?_⟩
  refine .cons (y := 49 + 216 * k) (by unfold ValidDownStep longShootRaw; omega) ?_
  refine .cons (y := 65 + 288 * k) (by unfold ValidDownStep longShootRaw; omega) ?_
  refine .cons (y := 43 + 192 * k) (by unfold ValidDownStep shortShootRaw; omega) ?_
  exact .nil _

/-! ## Section 3: Radius-`D` local-comparison obstruction -/

/-- Every short-shoot child is `3 (mod 4)`, hence automatically a whorl-group root. -/
theorem shortShoot_is_whorl_root {x : Nat} (hodd : x % 2 = 1) (hmod3 : x % 3 = 2) :
    shortShootRaw x % 4 = 3 ∧ shortShootRaw x % 8 ≠ 5 := by
  unfold shortShootRaw
  omega

/-- Every long-shoot child is `1 (mod 8)`, hence automatically a whorl-group root. -/
theorem longShoot_is_whorl_root {x : Nat} (hodd : x % 2 = 1) (hmod3 : x % 3 = 1) :
    longShootRaw x % 8 = 1 ∧ longShootRaw x % 8 ≠ 5 := by
  unfold longShootRaw
  omega

/-- Number of shoot steps (`short` or `long`) in a downward path. -/
def shootCount : List DownMove → Nat
  | [] => 0
  | .plant :: rest => shootCount rest
  | .short :: rest => shootCount rest + 1
  | .long :: rest => shootCount rest + 1

/-- Iterated short-shoot parent move `x ↦ (3 * x + 1) / 2`. -/
def upRedIter : Nat → Nat → Nat
  | 0, x => x
  | a + 1, x => shortShootParentRaw (upRedIter a x)

/-- Exact formula for `a ≤ D` upward parent steps when `2 ^ (D + 2) ∣ m + 1`,
    showing every intermediate ancestor is `3 (mod 4)` (starts its own whorl group). -/
theorem upRedIter_exact {D m a : Nat} (h2 : 2 ^ (D + 2) ∣ m + 1) (ha : a ≤ D) :
    2 ^ a * (upRedIter a m + 1) = 3 ^ a * (m + 1) ∧ upRedIter a m % 4 = 3 := by
  induction a with
  | zero =>
    have h4 : 4 ∣ m + 1 := by
      have h4pow : 4 ∣ 2 ^ (D + 2) := by
        rw [Nat.pow_add]
        exact ⟨2 ^ D, by simp [Nat.mul_comm]⟩
      exact Nat.dvd_trans h4pow h2
    obtain ⟨q, hq⟩ := h4
    refine ⟨by simp [upRedIter], ?_⟩
    simp only [upRedIter]
    omega
  | succ k ih =>
    obtain ⟨hk_eq, hk_mod4⟩ := ih (by omega)
    have hstep : 2 * (shortShootParentRaw (upRedIter k m) + 1) = 3 * (upRedIter k m + 1) := by
      unfold shortShootParentRaw
      omega
    have heq : 2 ^ (k + 1) * (upRedIter (k + 1) m + 1) = 3 ^ (k + 1) * (m + 1) := by
      change 2 ^ (k + 1) * (shortShootParentRaw (upRedIter k m) + 1) = 3 ^ (k + 1) * (m + 1)
      rw [Nat.pow_succ, Nat.mul_assoc, hstep,
          ← Nat.mul_assoc, Nat.mul_comm (2 ^ k) 3, Nat.mul_assoc, hk_eq,
          ← Nat.mul_assoc, Nat.mul_comm 3 (3 ^ k), Nat.pow_succ]
    have hpow_div : 2 ^ (k + 3) ∣ 2 ^ (D + 2) := by
      refine ⟨2 ^ (D - (k + 1)), ?_⟩
      rw [← Nat.pow_add]
      congr 1
      omega
    have hdiv_m : 2 ^ (k + 3) ∣ m + 1 := Nat.dvd_trans hpow_div h2
    obtain ⟨q, hq⟩ := hdiv_m
    have hsplit : 2 ^ (k + 3) = 2 ^ (k + 1) * 4 := by
      rw [show k + 3 = (k + 1) + 2 by omega, Nat.pow_add]
    have hdiv_lhs : 2 ^ (k + 1) * (upRedIter (k + 1) m + 1) =
        2 ^ (k + 1) * (4 * (3 ^ (k + 1) * q)) := by
      rw [heq, hq, hsplit]
      calc 3 ^ (k + 1) * (2 ^ (k + 1) * 4 * q)
          = 3 ^ (k + 1) * (2 ^ (k + 1) * (4 * q)) := by rw [Nat.mul_assoc (2 ^ (k + 1))]
        _ = 2 ^ (k + 1) * (3 ^ (k + 1) * (4 * q)) := Nat.mul_left_comm _ _ _
        _ = 2 ^ (k + 1) * (4 * (3 ^ (k + 1) * q)) := by rw [Nat.mul_left_comm (3 ^ (k + 1)) 4 q]
    have hpos : 2 ^ (k + 1) > 0 := Nat.pow_pos (by omega)
    have hcancel : upRedIter (k + 1) m + 1 = 4 * (3 ^ (k + 1) * q) :=
      Nat.eq_of_mul_eq_mul_left hpos hdiv_lhs
    exact ⟨heq, by omega⟩

/-- Helper: `2 ^ n ≤ 3 ^ n` for all `n`. -/
theorem two_pow_le_three_pow (n : Nat) : 2 ^ n ≤ 3 ^ n := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih (by omega)

/-- Helper: `b ≤ a → 2 ^ a * 3 ^ b ≤ 2 ^ b * 3 ^ a`. -/
theorem two_three_cross_le {a b : Nat} (h : b ≤ a) :
    2 ^ a * 3 ^ b ≤ 2 ^ b * 3 ^ a := by
  have h1 : a = b + (a - b) := by omega
  rw [h1, Nat.pow_add, Nat.pow_add]
  have hle : 2 ^ (a - b) ≤ 3 ^ (a - b) := two_pow_le_three_pow (a - b)
  calc 2 ^ b * 2 ^ (a - b) * 3 ^ b
      = (2 ^ b * 3 ^ b) * 2 ^ (a - b) := by
        rw [Nat.mul_assoc, Nat.mul_comm (2 ^ (a - b)) (3 ^ b), ← Nat.mul_assoc]
    _ ≤ (2 ^ b * 3 ^ b) * 3 ^ (a - b) := Nat.mul_le_mul_left _ hle
    _ = 2 ^ b * (3 ^ b * 3 ^ (a - b)) := by rw [Nat.mul_assoc]

/-- Helper: when `b ≤ D` and `a ≤ e` and `3 ^ D ∣ m`, `2 ^ a * 3 ^ b ∣ 2 ^ e * 3 ^ a * m`. -/
theorem den_dvd_numL_mul_m {D m a b e : Nat}
    (h3 : 3 ^ D ∣ m) (hbD : b ≤ D) (hae : a ≤ e) :
    2 ^ a * 3 ^ b ∣ 2 ^ e * 3 ^ a * m := by
  obtain ⟨qm, hqm⟩ := h3
  have h2 : 2 ^ e = 2 ^ a * 2 ^ (e - a) := by
    rw [← Nat.pow_add]; congr 1; omega
  have h3d : 3 ^ D = 3 ^ b * 3 ^ (D - b) := by
    rw [← Nat.pow_add]; congr 1; omega
  refine ⟨2 ^ (e - a) * 3 ^ a * (3 ^ (D - b) * qm), ?_⟩
  rw [hqm, h2, h3d]
  calc 2 ^ a * 2 ^ (e - a) * 3 ^ a * (3 ^ b * 3 ^ (D - b) * qm)
      = 2 ^ a * (2 ^ (e - a) * 3 ^ a) * (3 ^ b * (3 ^ (D - b) * qm)) := by
        simp only [Nat.mul_assoc]
    _ = 2 ^ a * (3 ^ b * ((2 ^ (e - a) * 3 ^ a) * (3 ^ (D - b) * qm))) := by
        rw [Nat.mul_assoc (2 ^ a), Nat.mul_left_comm (2 ^ (e - a) * 3 ^ a) (3 ^ b)]
    _ = 2 ^ a * 3 ^ b * (2 ^ (e - a) * 3 ^ a * (3 ^ (D - b) * qm)) := by
        rw [← Nat.mul_assoc]

/-- Pure-`Nat` affine invariant maintained along any downward path from `upRedIter a m`. -/
private structure AffineState (m a b e x : Nat) where
  numZ : Nat
  eq_val : 2 ^ a * 3 ^ b * x = 2 ^ e * 3 ^ a * m + numZ
  bound_L : numZ + 2 ^ a * 3 ^ b ≤ 2 ^ e * 3 ^ a
  e_ge_b : b ≤ e
  lower_z : b ≤ a → 2 ^ b * 3 ^ a ≤ numZ + 2 ^ a * 3 ^ b

private def moveShootInc : DownMove → Nat
  | .plant => 0
  | .short => 1
  | .long => 1

private def moveTwoInc : DownMove → Nat
  | .plant => 2
  | .short => 1
  | .long => 2

private def affine_step {D m a b e x y : Nat} {mv : DownMove}
    (h3 : 3 ^ D ∣ m)
    (hstep : ValidDownStep mv x y)
    (hb_next : b + moveShootInc mv ≤ D)
    (st : AffineState m a b e x) :
    AffineState m a (b + moveShootInc mv) (e + moveTwoInc mv) y := by
  have he_ge := st.e_ge_b
  cases mv with
  | plant =>
    simp only [moveShootInc, moveTwoInc, Nat.add_zero] at hb_next ⊢
    have hy : y = 4 * x + 1 := hstep
    refine ⟨4 * st.numZ + 2 ^ a * 3 ^ b, ?_, ?_, by omega, ?_⟩
    · rw [hy, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc,
          Nat.mul_comm (2 ^ a * 3 ^ b) 4, Nat.mul_assoc, st.eq_val,
          Nat.mul_add, Nat.pow_add]
      have h4 : 2 ^ 2 = 4 := rfl
      rw [h4]
      have hmul : 4 * (2 ^ e * 3 ^ a * m) = 2 ^ e * 4 * 3 ^ a * m := by
        rw [Nat.mul_comm (2 ^ e) 4]; simp only [Nat.mul_assoc]
      omega
    · rw [Nat.pow_add]
      have h4 : 2 ^ 2 = 4 := rfl
      rw [h4]
      have hmul : 2 ^ e * 4 * 3 ^ a = 4 * (2 ^ e * 3 ^ a) := by
        rw [Nat.mul_comm (2 ^ e) 4, Nat.mul_assoc]
      have hle := st.bound_L
      omega
    · intro hba
      have hlow := st.lower_z hba
      omega
  | short =>
    simp only [moveShootInc, moveTwoInc] at hb_next ⊢
    rcases hstep with ⟨_, hmod3, hy⟩
    have h3y : 3 * y + 1 = 2 * x := by unfold shortShootRaw at hy; omega
    have hnumZ_ge : 2 ^ a * 3 ^ b ≤ 2 * st.numZ := by
      by_cases hba : b + 1 ≤ a
      · have hlow := st.lower_z (by omega)
        have hcross : 2 ^ a * 3 ^ (b + 1) ≤ 2 ^ (b + 1) * 3 ^ a := two_three_cross_le hba
        rw [Nat.pow_succ, Nat.pow_succ] at hcross
        have hc1 : 2 ^ a * (3 ^ b * 3) = 3 * (2 ^ a * 3 ^ b) := by
          rw [Nat.mul_comm (3 ^ b) 3, Nat.mul_left_comm (2 ^ a) 3]
        have hc2 : 2 ^ b * 2 * 3 ^ a = 2 * (2 ^ b * 3 ^ a) := by
          rw [Nat.mul_comm (2 ^ b) 2, Nat.mul_assoc]
        rw [hc1, hc2] at hcross
        omega
      · have hab : a ≤ b := by omega
        have hdiv : 2 ^ a * 3 ^ b ∣ 2 ^ e * 3 ^ a * m :=
          den_dvd_numL_mul_m h3 (by omega) (by omega)
        have hdivZ : 2 ^ a * 3 ^ b ∣ st.numZ := by
          obtain ⟨q, hq⟩ := hdiv
          refine ⟨x - q, ?_⟩
          have hxq : 2 ^ a * 3 ^ b * q ≤ 2 ^ a * 3 ^ b * x := by
            rw [st.eq_val, ← hq]; exact Nat.le_add_right _ _
          rw [Nat.mul_sub_left_distrib, ← hq, st.eq_val]
          omega
        obtain ⟨z, hz⟩ := hdivZ
        have hz_pos : z ≥ 1 := by
          by_cases hz0 : z = 0
          · exfalso
            have hnumZ0 : st.numZ = 0 := by rw [hz, hz0, Nat.mul_zero]
            have hdiv_next : 2 ^ a * 3 ^ (b + 1) ∣ 2 ^ (e + 1) * 3 ^ a * m :=
              den_dvd_numL_mul_m h3 hb_next (by omega)
            have hlhs : 2 ^ a * 3 ^ (b + 1) * y + 2 ^ a * 3 ^ b = 2 ^ (e + 1) * 3 ^ a * m := by
              have h1 : 2 ^ a * 3 ^ b * (3 * y + 1) = 2 ^ a * 3 ^ b * (2 * x) := by rw [h3y]
              rw [Nat.mul_add, Nat.mul_one] at h1
              have h2 : 2 ^ a * 3 ^ b * (3 * y) = 2 ^ a * 3 ^ (b + 1) * y := by
                rw [Nat.pow_succ]; simp only [Nat.mul_assoc]
              have h3' : 2 ^ a * 3 ^ b * (2 * x) = 2 * (2 ^ a * 3 ^ b * x) := by
                rw [Nat.mul_left_comm (2 ^ a * 3 ^ b) 2]
              rw [h2, h3', st.eq_val, hnumZ0] at h1
              rw [h1, Nat.add_zero, Nat.pow_succ, Nat.mul_comm (2 ^ e) 2]; simp only [Nat.mul_assoc]
            obtain ⟨q, hq⟩ := hdiv_next
            have hden_pos : 2 ^ a * 3 ^ b > 0 :=
              Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
            have hmul3 : 2 ^ a * 3 ^ (b + 1) = 2 ^ a * 3 ^ b * 3 := by
              rw [Nat.pow_succ, ← Nat.mul_assoc]
            rw [hmul3] at hlhs hq
            rw [hq] at hlhs
            have hcancel : 3 * y + 1 = 3 * q := by
              have hfac : 2 ^ a * 3 ^ b * (3 * y + 1) = 2 ^ a * 3 ^ b * (3 * q) := by
                rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, ← Nat.mul_assoc]
                exact hlhs
              exact Nat.eq_of_mul_eq_mul_left hden_pos hfac
            omega
          · omega
        rw [hz]
        have : 2 ^ a * 3 ^ b * 1 ≤ 2 ^ a * 3 ^ b * z := Nat.mul_le_mul_left _ hz_pos
        omega
    refine ⟨2 * st.numZ - 2 ^ a * 3 ^ b, ?_, ?_, by omega, ?_⟩
    · have h1 : 2 ^ a * 3 ^ b * (3 * y + 1) = 2 ^ a * 3 ^ b * (2 * x) := by rw [h3y]
      rw [Nat.mul_add, Nat.mul_one] at h1
      have h2 : 2 ^ a * 3 ^ b * (3 * y) = 2 ^ a * 3 ^ (b + 1) * y := by
        rw [Nat.pow_succ]; simp only [Nat.mul_assoc]
      have h3' : 2 ^ a * 3 ^ b * (2 * x) = 2 * (2 ^ a * 3 ^ b * x) := by
        rw [Nat.mul_left_comm (2 ^ a * 3 ^ b) 2]
      rw [h2, h3', st.eq_val, Nat.mul_add] at h1
      have h4 : 2 * (2 ^ e * 3 ^ a * m) = 2 ^ (e + 1) * 3 ^ a * m := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ e) 2]; simp only [Nat.mul_assoc]
      rw [h4] at h1
      omega
    · have hden : 2 ^ a * 3 ^ (b + 1) = 3 * (2 ^ a * 3 ^ b) := by
        rw [Nat.pow_succ, Nat.mul_comm (3 ^ b) 3, Nat.mul_left_comm (2 ^ a) 3]
      have hnum : 2 ^ (e + 1) * 3 ^ a = 2 * (2 ^ e * 3 ^ a) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ e) 2, Nat.mul_assoc]
      rw [hden, hnum]
      have hle := st.bound_L
      omega
    · intro hba
      have hlow := st.lower_z (by omega)
      have hden : 2 ^ a * 3 ^ (b + 1) = 3 * (2 ^ a * 3 ^ b) := by
        rw [Nat.pow_succ, Nat.mul_comm (3 ^ b) 3, Nat.mul_left_comm (2 ^ a) 3]
      have hlhs : 2 ^ (b + 1) * 3 ^ a = 2 * (2 ^ b * 3 ^ a) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ b) 2, Nat.mul_assoc]
      rw [hden, hlhs]
      omega
  | long =>
    simp only [moveShootInc, moveTwoInc] at hb_next ⊢
    rcases hstep with ⟨_, hmod3, _, hy⟩
    have h3y : 3 * y + 1 = 4 * x := by unfold longShootRaw at hy; omega
    have hnumZ_ge : 2 ^ a * 3 ^ b ≤ 4 * st.numZ := by
      by_cases hba : b + 1 ≤ a
      · have hlow := st.lower_z (by omega)
        have hcross : 2 ^ a * 3 ^ (b + 1) ≤ 2 ^ (b + 1) * 3 ^ a := two_three_cross_le hba
        rw [Nat.pow_succ, Nat.pow_succ] at hcross
        have hc1 : 2 ^ a * (3 ^ b * 3) = 3 * (2 ^ a * 3 ^ b) := by
          rw [Nat.mul_comm (3 ^ b) 3, Nat.mul_left_comm (2 ^ a) 3]
        have hc2 : 2 ^ b * 2 * 3 ^ a = 2 * (2 ^ b * 3 ^ a) := by
          rw [Nat.mul_comm (2 ^ b) 2, Nat.mul_assoc]
        rw [hc1, hc2] at hcross
        omega
      · have hab : a ≤ b := by omega
        have hdiv : 2 ^ a * 3 ^ b ∣ 2 ^ e * 3 ^ a * m :=
          den_dvd_numL_mul_m h3 (by omega) (by omega)
        have hdivZ : 2 ^ a * 3 ^ b ∣ st.numZ := by
          obtain ⟨q, hq⟩ := hdiv
          refine ⟨x - q, ?_⟩
          have hxq : 2 ^ a * 3 ^ b * q ≤ 2 ^ a * 3 ^ b * x := by
            rw [st.eq_val, ← hq]; exact Nat.le_add_right _ _
          rw [Nat.mul_sub_left_distrib, ← hq, st.eq_val]
          omega
        obtain ⟨z, hz⟩ := hdivZ
        have hz_pos : z ≥ 1 := by
          by_cases hz0 : z = 0
          · exfalso
            have hnumZ0 : st.numZ = 0 := by rw [hz, hz0, Nat.mul_zero]
            have hdiv_next : 2 ^ a * 3 ^ (b + 1) ∣ 2 ^ (e + 2) * 3 ^ a * m :=
              den_dvd_numL_mul_m h3 hb_next (by omega)
            have hlhs : 2 ^ a * 3 ^ (b + 1) * y + 2 ^ a * 3 ^ b = 2 ^ (e + 2) * 3 ^ a * m := by
              have h1 : 2 ^ a * 3 ^ b * (3 * y + 1) = 2 ^ a * 3 ^ b * (4 * x) := by rw [h3y]
              rw [Nat.mul_add, Nat.mul_one] at h1
              have h2 : 2 ^ a * 3 ^ b * (3 * y) = 2 ^ a * 3 ^ (b + 1) * y := by
                rw [Nat.pow_succ]; simp only [Nat.mul_assoc]
              have h3' : 2 ^ a * 3 ^ b * (4 * x) = 4 * (2 ^ a * 3 ^ b * x) := by
                rw [Nat.mul_left_comm (2 ^ a * 3 ^ b) 4]
              rw [h2, h3', st.eq_val, hnumZ0] at h1
              rw [h1, Nat.add_zero, Nat.pow_add]
              have h4 : 2 ^ 2 = 4 := rfl
              rw [h4, Nat.mul_comm (2 ^ e) 4]; simp only [Nat.mul_assoc]
            obtain ⟨q, hq⟩ := hdiv_next
            have hden_pos : 2 ^ a * 3 ^ b > 0 :=
              Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
            have hmul3 : 2 ^ a * 3 ^ (b + 1) = 2 ^ a * 3 ^ b * 3 := by
              rw [Nat.pow_succ, ← Nat.mul_assoc]
            rw [hmul3] at hlhs hq
            rw [hq] at hlhs
            have hcancel : 3 * y + 1 = 3 * q := by
              have hfac : 2 ^ a * 3 ^ b * (3 * y + 1) = 2 ^ a * 3 ^ b * (3 * q) := by
                rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, ← Nat.mul_assoc]
                exact hlhs
              exact Nat.eq_of_mul_eq_mul_left hden_pos hfac
            omega
          · omega
        rw [hz]
        have : 2 ^ a * 3 ^ b * 1 ≤ 2 ^ a * 3 ^ b * z := Nat.mul_le_mul_left _ hz_pos
        omega
    refine ⟨4 * st.numZ - 2 ^ a * 3 ^ b, ?_, ?_, by omega, ?_⟩
    · have h1 : 2 ^ a * 3 ^ b * (3 * y + 1) = 2 ^ a * 3 ^ b * (4 * x) := by rw [h3y]
      rw [Nat.mul_add, Nat.mul_one] at h1
      have h2 : 2 ^ a * 3 ^ b * (3 * y) = 2 ^ a * 3 ^ (b + 1) * y := by
        rw [Nat.pow_succ]; simp only [Nat.mul_assoc]
      have h3' : 2 ^ a * 3 ^ b * (4 * x) = 4 * (2 ^ a * 3 ^ b * x) := by
        rw [Nat.mul_left_comm (2 ^ a * 3 ^ b) 4]
      rw [h2, h3', st.eq_val, Nat.mul_add] at h1
      have h4 : 4 * (2 ^ e * 3 ^ a * m) = 2 ^ (e + 2) * 3 ^ a * m := by
        rw [Nat.pow_add]
        have h4' : 2 ^ 2 = 4 := rfl
        rw [h4', Nat.mul_comm (2 ^ e) 4]; simp only [Nat.mul_assoc]
      rw [h4] at h1
      omega
    · have hden : 2 ^ a * 3 ^ (b + 1) = 3 * (2 ^ a * 3 ^ b) := by
        rw [Nat.pow_succ, Nat.mul_comm (3 ^ b) 3, Nat.mul_left_comm (2 ^ a) 3]
      have hnum : 2 ^ (e + 2) * 3 ^ a = 4 * (2 ^ e * 3 ^ a) := by
        rw [Nat.pow_add]
        have h4' : 2 ^ 2 = 4 := rfl
        rw [h4', Nat.mul_comm (2 ^ e) 4, Nat.mul_assoc]
      rw [hden, hnum]
      have hle := st.bound_L
      omega
    · intro hba
      have hlow := st.lower_z (by omega)
      have hden : 2 ^ a * 3 ^ (b + 1) = 3 * (2 ^ a * 3 ^ b) := by
        rw [Nat.pow_succ, Nat.mul_comm (3 ^ b) 3, Nat.mul_left_comm (2 ^ a) 3]
      have hlhs : 2 ^ (b + 1) * 3 ^ a = 2 * (2 ^ b * 3 ^ a) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ b) 2, Nat.mul_assoc]
      rw [hden, hlhs]
      omega

private theorem affine_path {D m a : Nat} (h3 : 3 ^ D ∣ m)
    {path : List DownMove} {b e x y : Nat}
    (hpath : ValidDownPath path x y)
    (hb : b + shootCount path ≤ D)
    (st : AffineState m a b e x) :
    ∃ b' e', Nonempty (AffineState m a b' e' y) := by
  induction hpath generalizing b e with
  | nil x => exact ⟨b, e, ⟨st⟩⟩
  | @cons mv rest x mid z hstep hrest ih =>
    have hnext : b + moveShootInc mv + shootCount rest ≤ D := by
      cases mv <;> simp [shootCount, moveShootInc] at hb ⊢ <;> omega
    have hb1 : b + moveShootInc mv ≤ D := by omega
    have st' := affine_step h3 hstep hb1 st
    exact ih hnext st'

/-- **Radius-`D` local-comparison obstruction:**
    If `3 ^ D ∣ m` and `2 ^ (D + 2) ∣ m + 1`, then no path going up `a ≤ D`
    parent steps and down at most `D` shoot steps (with any number of
    plantings) can reach a node smaller than `m`. -/
theorem radius_D_obstruction {D m a y : Nat} {path : List DownMove}
    (h3 : 3 ^ D ∣ m) (h2 : 2 ^ (D + 2) ∣ m + 1)
    (ha : a ≤ D)
    (hpath : ValidDownPath path (upRedIter a m) y)
    (hshoots : shootCount path ≤ D) :
    m ≤ y := by
  obtain ⟨hup_eq, _⟩ := upRedIter_exact h2 ha
  have h23 : 2 ^ a ≤ 3 ^ a := two_pow_le_three_pow a
  have st0 : AffineState m a 0 0 (upRedIter a m) := by
    refine ⟨3 ^ a - 2 ^ a, ?_, ?_, by omega, ?_⟩
    · simp only [Nat.pow_zero, Nat.mul_one, Nat.one_mul]
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one] at hup_eq
      omega
    · simp only [Nat.pow_zero, Nat.mul_one, Nat.one_mul]
      omega
    · intro _
      simp only [Nat.pow_zero, Nat.mul_one, Nat.one_mul]
      omega
  obtain ⟨b', e', ⟨stEnd⟩⟩ := affine_path h3 hpath (by omega) st0
  have hL_ge : 2 ^ a * 3 ^ b' ≤ 2 ^ e' * 3 ^ a := by
    have := stEnd.bound_L
    omega
  have hmul_m : 2 ^ a * 3 ^ b' * m ≤ 2 ^ a * 3 ^ b' * y := by
    calc 2 ^ a * 3 ^ b' * m
        ≤ 2 ^ e' * 3 ^ a * m := Nat.mul_le_mul_right m hL_ge
      _ ≤ 2 ^ e' * 3 ^ a * m + stEnd.numZ := Nat.le_add_right _ _
      _ = 2 ^ a * 3 ^ b' * y := stEnd.eq_val.symm
  have hpos : 2 ^ a * 3 ^ b' > 0 :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  exact Nat.le_of_mul_le_mul_left hmul_m hpos

/-! ## Section 4: All-red limbs from the trunk into the radius-`D` obstruction -/

/-- Exact `r`-step short-shoot run from `x` when `3 ^ r ∣ x + 1`. -/
theorem shortShoot_run_exact (r x : Nat) (hodd : x % 2 = 1) (hdiv : 3 ^ r ∣ x + 1) :
    ∃ y, ValidDownPath (List.replicate r DownMove.short) x y ∧
      3 ^ r * (y + 1) = 2 ^ r * (x + 1) ∧ y % 2 = 1 := by
  induction r generalizing x with
  | zero =>
    exact ⟨x, .nil x, by simp, hodd⟩
  | succ k ih =>
    obtain ⟨q, hq⟩ := hdiv
    have hx_mod3 : x % 3 = 2 := by
      rw [Nat.pow_succ] at hq
      have h3 : 3 * (3 ^ k * q) = x + 1 := by
        rw [hq, Nat.mul_comm (3 ^ k) 3, Nat.mul_assoc]
      omega
    let x1 := shortShootRaw x
    have hx1_eq : 3 * (x1 + 1) = 2 * (x + 1) := by
      unfold x1 shortShootRaw
      omega
    have hx1_odd : x1 % 2 = 1 := by
      unfold x1 shortShootRaw
      omega
    have hx1_div : 3 ^ k ∣ x1 + 1 := by
      refine ⟨2 * q, ?_⟩
      rw [Nat.pow_succ] at hq
      have h3eq : 3 * (x1 + 1) = 3 * (3 ^ k * (2 * q)) := by
        rw [hx1_eq, hq]
        calc 2 * (3 ^ k * 3 * q)
            = 2 * (3 * (3 ^ k * q)) := by rw [Nat.mul_comm (3 ^ k) 3, Nat.mul_assoc]
          _ = 3 * (2 * (3 ^ k * q)) := Nat.mul_left_comm _ _ _
          _ = 3 * (3 ^ k * (2 * q)) := by rw [Nat.mul_left_comm 2 (3 ^ k) q]
      exact Nat.eq_of_mul_eq_mul_left (by omega) h3eq
    obtain ⟨y, hpath, hy_eq, hy_odd⟩ := ih x1 hx1_odd hx1_div
    refine ⟨y, ?_, ?_, hy_odd⟩
    · rw [List.replicate_succ]
      exact .cons ⟨hodd, hx_mod3, rfl⟩ hpath
    · rw [Nat.pow_succ, Nat.pow_succ]
      calc 3 ^ k * 3 * (y + 1)
          = 3 * (3 ^ k * (y + 1)) := by rw [Nat.mul_comm (3 ^ k) 3, Nat.mul_assoc]
        _ = 3 * (2 ^ k * (x1 + 1)) := by rw [hy_eq]
        _ = 2 ^ k * (3 * (x1 + 1)) := Nat.mul_left_comm _ _ _
        _ = 2 ^ k * (2 * (x + 1)) := by rw [hx1_eq]
        _ = 2 ^ k * 2 * (x + 1) := by rw [← Nat.mul_assoc]

/-- Helper: `2 ^ a` and `3 ^ b` are coprime, so `2 ^ a ∣ 3 ^ b * c → 2 ^ a ∣ c`. -/
theorem two_pow_dvd_of_mul_three_pow {a b c : Nat} (h : 2 ^ a ∣ 3 ^ b * c) : 2 ^ a ∣ c := by
  have hcop : Nat.Coprime (2 ^ a) (3 ^ b) :=
    Nat.Coprime.pow a b (by decide : Nat.Coprime 2 3)
  exact hcop.dvd_of_dvd_mul_left h

/-- **All-red limb from trunk `1` into the radius-`D` obstruction family:**
    If `n` satisfies `2 ^ (D + 1) * (P^n(1) + 1) ≡ 3 ^ (D + 1) (mod 3 ^ (2 * D + 1))`,
    then `D + 1` consecutive short shoots from `P^n(1)` land on a vine `m`
    with `3 ^ D ∣ m` and `2 ^ (D + 2) ∣ m + 1`. -/
theorem all_red_limb_from_trunk_exact {D n : Nat} (hD : D ≥ 1)
    (hcong : (2 ^ (D + 1) * (plantingIter n 1 + 1)) % 3 ^ (2 * D + 1) =
             3 ^ (D + 1) % 3 ^ (2 * D + 1)) :
    ∃ m, ValidDownPath (List.replicate (D + 1) DownMove.short) (plantingIter n 1) m ∧
      3 ^ D ∣ m ∧ 2 ^ (D + 2) ∣ m + 1 ∧ isVine m := by
  let p := plantingIter n 1
  have hp_odd : p % 2 = 1 := plantingIter_odd n 1 (by decide)
  have hp_even_plus : 2 ∣ p + 1 := ⟨(p + 1) / 2, by omega⟩
  have h3_div_lhs : 3 ^ (D + 1) ∣ 2 ^ (D + 1) * (p + 1) := by
    have hpow_le : 3 ^ (D + 1) ∣ 3 ^ (2 * D + 1) := by
      refine ⟨3 ^ D, ?_⟩
      rw [← Nat.pow_add]; congr 1; omega
    have hmod_sub : (2 ^ (D + 1) * (p + 1)) % 3 ^ (D + 1) = 0 := by
      have h1 : (2 ^ (D + 1) * (p + 1)) % 3 ^ (2 * D + 1) % 3 ^ (D + 1) =
                (3 ^ (D + 1) % 3 ^ (2 * D + 1)) % 3 ^ (D + 1) := by rw [hcong]
      rw [Nat.mod_mod_of_dvd _ hpow_le, Nat.mod_mod_of_dvd _ hpow_le, Nat.mod_self] at h1
      exact h1
    exact Nat.dvd_of_mod_eq_zero hmod_sub
  have h3_div_p : 3 ^ (D + 1) ∣ p + 1 := by
    have hcop : Nat.Coprime (3 ^ (D + 1)) (2 ^ (D + 1)) :=
      Nat.Coprime.pow (D + 1) (D + 1) (by decide : Nat.Coprime 3 2)
    exact hcop.dvd_of_dvd_mul_left h3_div_lhs
  obtain ⟨m, hpath, hm_eq, hm_odd⟩ := shortShoot_run_exact (D + 1) p hp_odd h3_div_p
  have h3D_m : 3 ^ D ∣ m := by
    have hmod : (3 ^ (D + 1) * (m + 1)) % 3 ^ (2 * D + 1) =
        (3 ^ (D + 1) * 1) % 3 ^ (2 * D + 1) := by
      rw [hm_eq, Nat.mul_one]; exact hcong
    have hpow_split : 3 ^ (2 * D + 1) = 3 ^ (D + 1) * 3 ^ D := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hpow_split, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hmod
    have hpos : 3 ^ (D + 1) > 0 := Nat.pow_pos (by omega)
    have hcancel : (m + 1) % 3 ^ D = 1 % 3 ^ D :=
      Nat.eq_of_mul_eq_mul_left hpos hmod
    have h3D_gt1 : 3 ^ D ≥ 3 := by
      have : 3 ^ 1 ≤ 3 ^ D := Nat.pow_le_pow_right (by omega) hD
      omega
    have h1mod : 1 % 3 ^ D = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1mod] at hcancel
    have hm_mod : m % 3 ^ D = 0 := by
      have hlt : m % 3 ^ D < 3 ^ D := Nat.mod_lt m (by omega)
      have hadd : (m + 1) % 3 ^ D = (m % 3 ^ D + 1) % 3 ^ D := by
        rw [Nat.add_mod, h1mod]
      rw [hadd] at hcancel
      by_cases hlast : m % 3 ^ D + 1 = 3 ^ D
      · rw [hlast, Nat.mod_self] at hcancel; omega
      · have hlt2 : m % 3 ^ D + 1 < 3 ^ D := by omega
        rw [Nat.mod_eq_of_lt hlt2] at hcancel; omega
    exact Nat.dvd_of_mod_eq_zero hm_mod
  have h2D2_m : 2 ^ (D + 2) ∣ m + 1 := by
    obtain ⟨kp, hkp⟩ := hp_even_plus
    have hdiv2 : 2 ^ (D + 2) ∣ 3 ^ (D + 1) * (m + 1) := by
      rw [hm_eq, hkp, Nat.pow_succ]
      exact ⟨kp, by simp only [Nat.mul_assoc]⟩
    exact two_pow_dvd_of_mul_three_pow hdiv2
  have hvine : isVine m := by
    refine ⟨hm_odd, ?_⟩
    have h3_dvd_3D : 3 ∣ 3 ^ D := by
      refine ⟨3 ^ (D - 1), ?_⟩
      have h1 : D = (D - 1) + 1 := by omega
      calc 3 ^ D = 3 ^ ((D - 1) + 1) := by rw [← h1]
        _ = 3 ^ (D - 1) * 3 := Nat.pow_succ 3 (D - 1)
        _ = 3 * 3 ^ (D - 1) := Nat.mul_comm _ _
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h3_dvd_3D h3D_m)
  exact ⟨m, hpath, h3D_m, h2D2_m, hvine⟩

/-- Fast modular exponentiation for base `4` (works up to `k < 2 ^ fuel`). -/
def powMod4Fuel : Nat → Nat → Nat → Nat
  | 0, _, m => 1 % m
  | fuel + 1, k, m =>
    if k = 0 then 1 % m
    else
      let half := powMod4Fuel fuel (k / 2) m
      let sq := (half * half) % m
      if k % 2 = 0 then sq else (sq * 4) % m

theorem powMod4Fuel_eq : ∀ fuel k m, k < 2 ^ fuel → powMod4Fuel fuel k m = 4 ^ k % m
  | 0, k, m, hk => by
    have hk0 : k = 0 := by omega
    subst hk0; simp [powMod4Fuel]
  | fuel + 1, k, m, hk => by
    unfold powMod4Fuel
    split
    · next h0 => subst h0; simp
    · next h0 =>
      have hhalf_lt : k / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ] at hk; omega
      have ih := powMod4Fuel_eq fuel (k / 2) m hhalf_lt
      simp only []
      rw [ih]
      have hsq : (4 ^ (k / 2) % m * (4 ^ (k / 2) % m)) % m = 4 ^ (2 * (k / 2)) % m := by
        rw [← Nat.mul_mod, ← Nat.pow_add, show k / 2 + k / 2 = 2 * (k / 2) by omega]
      rw [hsq]
      split
      · next hev =>
        have hkeq : 2 * (k / 2) = k := by omega
        rw [hkeq]
      · next hodd =>
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.pow_succ]
        congr 1
        congr 1
        omega

/-- Helper: `4 ^ (3 ^ k * t) % 3 ^ (k + 1) = 1`. -/
theorem four_pow_mul_period_mod_three_pow (k t : Nat) :
    4 ^ (3 ^ k * t) % 3 ^ (k + 1) = 1 := by
  rw [Nat.pow_mul]
  have h1 := four_pow_period_mod_three_pow k
  induction t with
  | zero =>
    have hgt : 3 ^ (k + 1) > 1 := by
      have : 3 ^ 1 ≤ 3 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    exact Nat.mod_eq_of_lt hgt
  | succ u ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih, h1, Nat.one_mul]
    have hgt : 3 ^ (k + 1) > 1 := by
      have : 3 ^ 1 ≤ 3 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    exact Nat.mod_eq_of_lt hgt

private theorem pow4_mod_eq (fuel k m r : Nat) (hk : k < 2 ^ fuel)
    (h : powMod4Fuel fuel k m = r) : 4 ^ k % m = r := by
  rw [← powMod4Fuel_eq fuel k m hk]
  exact h

private theorem trunk_all_red_helper (n0 k mod3 r fuel : Nat) (t : Nat)
    (hmod3 : mod3 = 3 ^ (k + 1))
    (hbase : powMod4Fuel fuel (n0 + 1) mod3 = r)
    (hfuel : n0 + 1 < 2 ^ fuel) :
    4 ^ (n0 + 3 ^ k * t + 1) % mod3 = r := by
  have hper : 4 ^ (3 ^ k * t) % mod3 = 1 := by
    rw [hmod3]; exact four_pow_mul_period_mod_three_pow k t
  have hsplit : n0 + 3 ^ k * t + 1 = (n0 + 1) + 3 ^ k * t := by omega
  rw [hsplit, Nat.pow_add, Nat.mul_mod, hper, Nat.mul_one, Nat.mod_mod]
  exact pow4_mod_eq fuel (n0 + 1) mod3 r hfuel hbase

theorem trunk_all_red_table_D1 (t : Nat) :
    (2 ^ 2 * (plantingIter (22 + 27 * t) 1 + 1)) % 3 ^ 3 = 3 ^ 2 % 3 ^ 3 := by
  have hform := plantingIter_one_formula (22 + 27 * t)
  have h4 : 4 ^ (22 + 3 ^ 3 * t + 1) % 81 = 25 :=
    trunk_all_red_helper 22 3 81 25 6 t rfl (by decide) (by decide)
  change 4 ^ (22 + 27 * t + 1) % 81 = 25 at h4
  omega

theorem trunk_all_red_table_D2 (t : Nat) :
    (2 ^ 3 * (plantingIter (175 + 243 * t) 1 + 1)) % 3 ^ 5 = 3 ^ 3 % 3 ^ 5 := by
  have hform := plantingIter_one_formula (175 + 243 * t)
  have h4 : 4 ^ (175 + 3 ^ 5 * t + 1) % 729 = 646 :=
    trunk_all_red_helper 175 5 729 646 9 t rfl (by decide) (by decide)
  change 4 ^ (175 + 243 * t + 1) % 729 = 646 at h4
  omega

theorem trunk_all_red_table_D3 (t : Nat) :
    (2 ^ 4 * (plantingIter (1174 + 2187 * t) 1 + 1)) % 3 ^ 7 = 3 ^ 4 % 3 ^ 7 := by
  have hform := plantingIter_one_formula (1174 + 2187 * t)
  have h4 : 4 ^ (1174 + 3 ^ 7 * t + 1) % 6561 = 5344 :=
    trunk_all_red_helper 1174 7 6561 5344 12 t rfl (by decide) (by decide)
  change 4 ^ (1174 + 2187 * t + 1) % 6561 = 5344 at h4
  omega

theorem trunk_all_red_table_D4 (t : Nat) :
    (2 ^ 5 * (plantingIter (13243 + 19683 * t) 1 + 1)) % 3 ^ 9 = 3 ^ 5 % 3 ^ 9 := by
  have hform := plantingIter_one_formula (13243 + 19683 * t)
  have h4 : 4 ^ (13243 + 3 ^ 9 * t + 1) % 59049 = 27700 :=
    trunk_all_red_helper 13243 9 59049 27700 15 t rfl (by decide) (by decide)
  change 4 ^ (13243 + 19683 * t + 1) % 59049 = 27700 at h4
  omega

theorem gap_family_starts :
    (3 ^ 1 ∣ 15 ∧ 2 ^ 3 ∣ 15 + 1) ∧
    (3 ^ 2 ∣ 63 ∧ 2 ^ 4 ∣ 63 + 1) ∧
    (3 ^ 3 ∣ 351 ∧ 2 ^ 5 ∣ 351 + 1) ∧
    (3 ^ 4 ∣ 1215 ∧ 2 ^ 6 ∣ 1215 + 1) := by
  decide

/-! ## Section 5: Pure-limb collar-vs-vine planting symmetry -/

/-- **Red-segment symmetry:** Short shoots preserve the relation `2 * x + 1`. -/
theorem shortShoot_preserves_two_mul_add_one {x : Nat}
    (hodd : x % 2 = 1) (hmod3 : x % 3 = 2) :
    (2 * x + 1) % 2 = 1 ∧ (2 * x + 1) % 3 = 2 ∧
    shortShootRaw (2 * x + 1) = 2 * shortShootRaw x + 1 := by
  unfold shortShootRaw
  omega

/-- **Green-segment symmetry:** Long shoots preserve the relation `2 * x - 1`. -/
theorem longShoot_preserves_two_mul_sub_one {x : Nat}
    (hodd : x % 2 = 1) (hmod3 : x % 3 = 1) (hge : x ≥ 5) :
    (2 * x - 1) % 2 = 1 ∧ (2 * x - 1) % 3 = 1 ∧ 2 * x - 1 ≥ 5 ∧
    longShootRaw (2 * x - 1) = 2 * longShootRaw x - 1 := by
  unfold longShootRaw
  omega

/-- Iterated short-shoot symmetry along an `r`-step red run: if `j —R^r→ v`,
    then `2 * j + 1 —R^r→ 2 * v + 1`. -/
theorem shortShoot_run_preserves_two_mul_add_one {r j v : Nat}
    (hpath : ValidDownPath (List.replicate r DownMove.short) j v) :
    ValidDownPath (List.replicate r DownMove.short) (2 * j + 1) (2 * v + 1) := by
  induction r generalizing j with
  | zero =>
    cases hpath
    exact .nil _
  | succ k ih =>
    rw [List.replicate_succ] at hpath ⊢
    cases hpath with
    | cons hstep hrest =>
      rcases hstep with ⟨hodd, hmod3, hmid⟩
      obtain ⟨h1, h2, h3⟩ := shortShoot_preserves_two_mul_add_one hodd hmod3
      refine .cons ⟨h1, h2, rfl⟩ ?_
      rw [h3, ← hmid]
      exact ih hrest

/-- **Planting at the collar vs planting at the vine (universal for any final
    red-run length `r ≥ 0`, including the neck case `r = 0`):**
    If `c` is the collar (last bearer taking a long shoot to joint `j`), and
    `j` takes `r` short shoots to vine `v`, then planting at the collar
    (`sprout c = 4 * c + 1`) followed by `r + 1` short shoots lands on `2 * v + 1`. -/
theorem collar_planting_reaches_two_vine_add_one {c j v r : Nat}
    (hc_odd : c % 2 = 1) (hc_mod3 : c % 3 = 1) (_hc_ge : c ≥ 5)
    (hj : j = longShootRaw c)
    (hred : ValidDownPath (List.replicate r DownMove.short) j v) :
    ValidDownPath (List.replicate (r + 1) DownMove.short) (sprout c) (2 * v + 1) := by
  have hfirst_odd : sprout c % 2 = 1 := by unfold sprout; omega
  have hfirst_mod3 : sprout c % 3 = 2 := by unfold sprout; omega
  have hfirst_val : shortShootRaw (sprout c) = 2 * j + 1 := by
    rw [hj]
    unfold sprout shortShootRaw longShootRaw
    omega
  rw [List.replicate_succ]
  refine .cons ⟨hfirst_odd, hfirst_mod3, hfirst_val.symm⟩ ?_
  exact shortShoot_run_preserves_two_mul_add_one hred

/-- Helper: `List.replicate (m + 1) a = List.replicate m a ++ [a]`. -/
theorem replicate_succ_append {α : Type} (m : Nat) (a : α) :
    List.replicate (m + 1) a = List.replicate m a ++ [a] := by
  induction m with
  | zero => rfl
  | succ p ih =>
    change a :: List.replicate (p + 1) a = a :: List.replicate p a ++ [a]
    rw [ih]
    rfl

/-- Exact `k`-step long-shoot run from `2 * v + 1` and `4 * v + 1` when `v = 3 ^ k * u`. -/
theorem green_segment_pair_exact {k u : Nat} (_hk : k ≥ 1)
    (_hu_odd : u % 2 = 1) (hu_ge : u ≥ 1) :
    let v := 3 ^ k * u
    let leftEnd := 4 ^ (k + 1) * u + 1
    let rightEnd := 2 * 4 ^ k * u + 1
    ValidDownPath (List.replicate k DownMove.long) (sprout v) leftEnd ∧
    ValidDownPath (List.replicate k DownMove.long) (2 * v + 1) rightEnd ∧
    leftEnd = 2 * rightEnd - 1 := by
  have hstep : ∀ t, t ≤ k →
      ValidDownPath (List.replicate t DownMove.long)
        (2 * (3 ^ k * u) + 1) (2 * 4 ^ t * 3 ^ (k - t) * u + 1) ∧
      ValidDownPath (List.replicate t DownMove.long)
        (4 * (3 ^ k * u) + 1) (4 ^ (t + 1) * 3 ^ (k - t) * u + 1) := by
    intro t ht
    induction t with
    | zero =>
      simp only [Nat.pow_zero, Nat.mul_one, Nat.sub_zero, Nat.zero_add, Nat.pow_one, Nat.mul_assoc]
      exact ⟨.nil _, .nil _⟩
    | succ m ih =>
      obtain ⟨hR, hL⟩ := ih (by omega)
      have hkm : k - m = (k - (m + 1)) + 1 := by omega
      have hpow_split : 3 ^ (k - m) = 3 * 3 ^ (k - (m + 1)) := by
        rw [hkm, Nat.pow_succ, Nat.mul_comm]
      have h4m_pos : 4 ^ m ≥ 1 := Nat.pow_pos (by omega)
      have h3_pos : 3 ^ (k - (m + 1)) ≥ 1 := Nat.pow_pos (by omega)
      have hstepR : ValidDownStep .long
          (2 * 4 ^ m * 3 ^ (k - m) * u + 1)
          (2 * 4 ^ (m + 1) * 3 ^ (k - (m + 1)) * u + 1) := by
        rw [hpow_split]
        let A := 4 ^ m
        let B := 3 ^ (k - (m + 1))
        have hodd : (2 * A * (3 * B) * u + 1) % 2 = 1 := by
          have : 2 * A * (3 * B) * u = 2 * (A * (3 * B) * u) := by simp only [Nat.mul_assoc]
          omega
        have hmod3 : (2 * A * (3 * B) * u + 1) % 3 = 1 := by
          have : 2 * A * (3 * B) * u = 3 * (2 * A * B * u) := by
            calc 2 * A * (3 * B) * u
                = 2 * A * (3 * (B * u)) := by rw [Nat.mul_assoc (2 * A), Nat.mul_assoc 3 B u]
              _ = 3 * (2 * A * (B * u)) := Nat.mul_left_comm (2 * A) 3 (B * u)
              _ = 3 * (2 * A * B * u) := by rw [Nat.mul_assoc (2 * A) B u]
          omega
        refine ⟨hodd, hmod3, ?_, ?_⟩
        · have h1 : 2 * A ≥ 2 := by omega
          have h2 : 3 * B ≥ 3 := by omega
          have h3 : 2 * A * (3 * B) ≥ 2 * 3 := Nat.mul_le_mul h1 h2
          have h4 : 2 * A * (3 * B) * u ≥ 6 * 1 := Nat.mul_le_mul h3 hu_ge
          show 2 * A * (3 * B) * u + 1 ≥ 5
          omega
        · unfold longShootRaw
          rw [Nat.pow_succ]
          have h1 : 4 * (2 * A * (3 * B) * u) = 3 * (2 * (A * 4) * B * u) := by
            calc 4 * (2 * A * (3 * B) * u)
                = 4 * (3 * (2 * A * B * u)) := by
                  congr 1
                  calc 2 * A * (3 * B) * u
                      = 2 * A * (3 * (B * u)) := by rw [Nat.mul_assoc (2 * A), Nat.mul_assoc 3 B u]
                    _ = 3 * (2 * A * (B * u)) := Nat.mul_left_comm (2 * A) 3 (B * u)
                    _ = 3 * (2 * A * B * u) := by rw [Nat.mul_assoc (2 * A) B u]
              _ = 3 * (4 * (2 * A * B * u)) := Nat.mul_left_comm 4 3 _
              _ = 3 * (2 * (A * 4) * B * u) := by
                  congr 1
                  calc 4 * (2 * A * B * u)
                      = 4 * (2 * A) * (B * u) := by rw [Nat.mul_assoc (2 * A) B u, ← Nat.mul_assoc 4 (2 * A)]
                    _ = 2 * (A * 4) * (B * u) := by
                        congr 1
                        rw [Nat.mul_left_comm 4 2 A, Nat.mul_comm 4 A]
                    _ = 2 * (A * 4) * B * u := (Nat.mul_assoc _ B u).symm
          show 2 * (A * 4) * B * u + 1 = (4 * (2 * A * (3 * B) * u + 1) - 1) / 3
          omega
      have hstepL : ValidDownStep .long
          (4 ^ (m + 1) * 3 ^ (k - m) * u + 1)
          (4 ^ (m + 1 + 1) * 3 ^ (k - (m + 1)) * u + 1) := by
        rw [hpow_split]
        let A := 4 ^ (m + 1)
        let B := 3 ^ (k - (m + 1))
        have hodd : (A * (3 * B) * u + 1) % 2 = 1 := by
          have hA : A = 4 * 4 ^ m := by
            show 4 ^ (m + 1) = 4 * 4 ^ m
            rw [Nat.pow_succ, Nat.mul_comm]
          have : A * (3 * B) * u = 2 * (2 * (4 ^ m * (3 * B) * u)) := by
            rw [hA]
            calc 4 * 4 ^ m * (3 * B) * u
                = 4 * (4 ^ m * (3 * B) * u) := by simp only [Nat.mul_assoc]
              _ = 2 * (2 * (4 ^ m * (3 * B) * u)) := by omega
          omega
        have hmod3 : (A * (3 * B) * u + 1) % 3 = 1 := by
          have : A * (3 * B) * u = 3 * (A * B * u) := by
            calc A * (3 * B) * u
                = A * (3 * (B * u)) := by rw [Nat.mul_assoc A, Nat.mul_assoc 3 B u]
              _ = 3 * (A * (B * u)) := Nat.mul_left_comm A 3 (B * u)
              _ = 3 * (A * B * u) := by rw [Nat.mul_assoc A B u]
          omega
        refine ⟨hodd, hmod3, ?_, ?_⟩
        · have h1 : A ≥ 4 := by
            show 4 ^ (m + 1) ≥ 4
            rw [Nat.pow_succ]; omega
          have h2 : 3 * B ≥ 3 := by omega
          have h3 : A * (3 * B) ≥ 4 * 3 := Nat.mul_le_mul h1 h2
          have h4 : A * (3 * B) * u ≥ 12 * 1 := Nat.mul_le_mul h3 hu_ge
          show A * (3 * B) * u + 1 ≥ 5
          omega
        · unfold longShootRaw
          have hAs : 4 ^ (m + 1 + 1) = A * 4 := Nat.pow_succ 4 (m + 1)
          rw [hAs]
          have h1 : 4 * (A * (3 * B) * u) = 3 * (A * 4 * B * u) := by
            calc 4 * (A * (3 * B) * u)
                = 4 * (3 * (A * B * u)) := by
                  congr 1
                  calc A * (3 * B) * u
                      = A * (3 * (B * u)) := by rw [Nat.mul_assoc A, Nat.mul_assoc 3 B u]
                    _ = 3 * (A * (B * u)) := Nat.mul_left_comm A 3 (B * u)
                    _ = 3 * (A * B * u) := by rw [Nat.mul_assoc A B u]
              _ = 3 * (4 * (A * B * u)) := Nat.mul_left_comm 4 3 _
              _ = 3 * (A * 4 * B * u) := by
                  congr 1
                  calc 4 * (A * B * u)
                      = 4 * A * (B * u) := by rw [Nat.mul_assoc A B u, ← Nat.mul_assoc 4 A]
                    _ = A * 4 * (B * u) := by rw [Nat.mul_comm 4 A]
                    _ = A * 4 * B * u := (Nat.mul_assoc _ B u).symm
          show A * 4 * B * u + 1 = (4 * (A * (3 * B) * u + 1) - 1) / 3
          omega
      rw [replicate_succ_append]
      exact ⟨hR.append (.cons hstepR (.nil _)), hL.append (.cons hstepL (.nil _))⟩
  obtain ⟨hR, hL⟩ := hstep k (Nat.le_refl k)
  simp only [Nat.sub_self, Nat.pow_zero, Nat.mul_one] at hR hL
  refine ⟨hL, hR, ?_⟩
  rw [Nat.pow_succ]
  have h1 : 4 ^ k * 4 * u = 2 * (2 * 4 ^ k * u) := by
    calc 4 ^ k * 4 * u = 4 * (4 ^ k * u) := by rw [Nat.mul_comm (4 ^ k) 4, Nat.mul_assoc]
      _ = 2 * (2 * 4 ^ k * u) := by rw [Nat.mul_assoc 2 (4 ^ k) u]; omega
  omega

/-- **Complementary exit theorem (collar vs vine):**
    For every vine `v = 3 ^ k * u` (`k ≥ 1`, `u` odd, `3 ∤ u`), after the shared
    `k`-step long-shoot segment from `4 * v + 1` (vine-planted) and `2 * v + 1`
    (collar-planted), **exactly one** terminates in a vine (`0 mod 3`) and the
    other enters a short-shoot (red) joint (`2 mod 3`). -/
theorem vine_vs_collar_complementary_exit {k u : Nat} (_hk : k ≥ 1)
    (_hu_odd : u % 2 = 1) (hu_ndiv3 : u % 3 ≠ 0) :
    let leftEnd := 4 ^ (k + 1) * u + 1
    let rightEnd := 2 * 4 ^ k * u + 1
    (u % 3 = 1 → isVine rightEnd ∧ isShortShootSource leftEnd) ∧
    (u % 3 = 2 → isVine leftEnd ∧ isShortShootSource rightEnd) ∧
    ((isVine leftEnd ∧ isShortShootSource rightEnd) ∨
     (isVine rightEnd ∧ isShortShootSource leftEnd)) := by
  have h4k : 4 ^ k % 3 = 1 := four_pow_mod_three k
  have h4k1 : 4 ^ (k + 1) % 3 = 1 := four_pow_mod_three (k + 1)
  have hLmod3 : (4 ^ (k + 1) * u + 1) % 3 = (u + 1) % 3 := by
    rw [Nat.add_mod, Nat.mul_mod, h4k1, Nat.one_mul, Nat.mod_mod, ← Nat.add_mod]
  have hRmod3 : (2 * 4 ^ k * u + 1) % 3 = (2 * u + 1) % 3 := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.mul_mod 2, h4k, Nat.mul_one, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
  have hLodd : (4 ^ (k + 1) * u + 1) % 2 = 1 := by
    rw [Nat.pow_succ]
    have : 4 ^ k * 4 * u = 2 * (2 * (4 ^ k * u)) := by
      calc 4 ^ k * 4 * u = 4 * (4 ^ k * u) := by rw [Nat.mul_comm (4 ^ k) 4, Nat.mul_assoc]
        _ = 2 * (2 * (4 ^ k * u)) := by omega
    omega
  have hRodd : (2 * 4 ^ k * u + 1) % 2 = 1 := by
    have : 2 * 4 ^ k * u = 2 * (4 ^ k * u) := Nat.mul_assoc 2 (4 ^ k) u
    omega
  have hu1 : u % 3 = 1 → isVine (2 * 4 ^ k * u + 1) ∧ isShortShootSource (4 ^ (k + 1) * u + 1) := by
    intro h
    refine ⟨⟨hRodd, ?_⟩, ⟨hLodd, ?_⟩⟩
    · rw [hRmod3]; omega
    · rw [hLmod3]; omega
  have hu2 : u % 3 = 2 → isVine (4 ^ (k + 1) * u + 1) ∧ isShortShootSource (2 * 4 ^ k * u + 1) := by
    intro h
    refine ⟨⟨hLodd, ?_⟩, ⟨hRodd, ?_⟩⟩
    · rw [hLmod3]; omega
    · rw [hRmod3]; omega
  refine ⟨hu1, hu2, ?_⟩
  have hcases : u % 3 = 1 ∨ u % 3 = 2 := by omega
  rcases hcases with h | h
  · exact Or.inr (hu1 h)
  · exact Or.inl (hu2 h)

/-- Concrete example from message [1185]: collar `31`, green-to-red joint `41`,
    vine `27 = 3 ^ 3 * 1`. Planting at `27` gives `109 →G 145 →G 193 →G 257`
    (red joint); planting at collar `31` gives `125 →R 83 →R 55 →G 73 →G 97 →G 129`
    (vine). -/
theorem example_limb_31_41_27 :
    longShootRaw 31 = 41 ∧ shortShootRaw 41 = 27 ∧ isVine 27 ∧
    sprout 27 = 109 ∧
    longShootRaw 109 = 145 ∧ longShootRaw 145 = 193 ∧ longShootRaw 193 = 257 ∧
    isShortShootSource 257 ∧
    sprout 31 = 125 ∧ shortShootRaw 125 = 83 ∧ shortShootRaw 83 = 55 ∧
    longShootRaw 55 = 73 ∧ longShootRaw 73 = 97 ∧ longShootRaw 97 = 129 ∧
    isVine 129 := by
  refine ⟨rfl, rfl, ⟨by decide, by decide⟩, rfl, rfl, rfl, rfl,
          ⟨by decide, by decide⟩, rfl, rfl, rfl, rfl, rfl, rfl, ⟨by decide, by decide⟩⟩

/-! ## Section 6: Bidirectional bearer-position identification and R2G1R1 collar sealing -/

/-- A bearer `b` is a **vine-tip** (`isVine b`) iff its planted seed `sprout b`
    begins immediately with a long shoot (green). -/
theorem bearer_vineTip_iff_planted_green {b : Nat} (hb_odd : b % 2 = 1) (hb_ge : b ≥ 3) :
    isVine b ↔ isLongShootSource (sprout b) := by
  unfold isVine isLongShootSource sprout
  constructor
  · intro ⟨_, h3⟩; refine ⟨by omega, by omega, by omega⟩
  · intro ⟨_, h3, _⟩; exact ⟨hb_odd, by omega⟩

/-- A bearer `b` is a **red bearer** (`b % 3 = 2`) iff its planted seed `sprout b`
    is immediately a vine (zero shoots). -/
theorem bearer_red_iff_planted_vine {b : Nat} (hb_odd : b % 2 = 1) :
    isShortShootSource b ↔ isVine (sprout b) := by
  unfold isShortShootSource isVine sprout
  constructor
  · intro ⟨_, h3⟩; exact ⟨by omega, by omega⟩
  · intro ⟨_, h3⟩; exact ⟨hb_odd, by omega⟩

/-- A bearer `b` is a **neck** (takes one long shoot straight into a vine, `r = 0`)
    iff its planted seed `sprout b` takes exactly one short shoot into a long-shoot
    source (red, then green). -/
theorem bearer_neck_iff_planted_RG {b : Nat} (hb_odd : b % 2 = 1) (hb_ge : b ≥ 5) :
    (isLongShootSource b ∧ isVine (longShootRaw b)) ↔
    (isShortShootSource (sprout b) ∧ isLongShootSource (shortShootRaw (sprout b))) := by
  unfold isLongShootSource isVine isShortShootSource sprout shortShootRaw longShootRaw
  constructor
  · intro ⟨⟨_, h3, _⟩, ⟨_, hv⟩⟩
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega, by omega⟩⟩
  · intro ⟨⟨_, h3⟩, ⟨_, hg, _⟩⟩
    refine ⟨⟨hb_odd, by omega, hb_ge⟩, ⟨by omega, by omega⟩⟩

/-- Helper: inverting a short-shoot run on `2 * x + 1`. If `2 * j + 1` takes `r`
    short shoots to `y`, then `y = 2 * v + 1` for a unique `v` such that `j`
    takes `r` short shoots to `v`. -/
theorem shortShoot_run_reflects_two_mul_add_one {r j y : Nat}
    (hj_odd : j % 2 = 1)
    (hpath : ValidDownPath (List.replicate r DownMove.short) (2 * j + 1) y) :
    ∃ v, y = 2 * v + 1 ∧ v % 2 = 1 ∧
      ValidDownPath (List.replicate r DownMove.short) j v := by
  induction r generalizing j with
  | zero =>
    cases hpath
    exact ⟨j, rfl, hj_odd, .nil j⟩
  | succ k ih =>
    rw [List.replicate_succ] at hpath
    cases hpath with
    | cons hstep hrest =>
      rcases hstep with ⟨_, hmod3, hmid⟩
      have hj_mod3 : j % 3 = 2 := by omega
      have hmid_eq : shortShootRaw (2 * j + 1) = 2 * shortShootRaw j + 1 := by
        unfold shortShootRaw; omega
      have hj1_odd : shortShootRaw j % 2 = 1 := by unfold shortShootRaw; omega
      rw [hmid, hmid_eq] at hrest
      obtain ⟨v, hv_eq, hv_odd, hv_path⟩ := ih hj1_odd hrest
      refine ⟨v, hv_eq, hv_odd, ?_⟩
      rw [List.replicate_succ]
      exact .cons ⟨hj_odd, hj_mod3, rfl⟩ hv_path

/-- **Bidirectional collar identification (for any `r ≥ 0`, including neck `r = 0`):**
    A bearer `b ≥ 5` takes a long shoot followed by `r` short shoots into a vine
    iff its planted seed `sprout b` takes `r + 1` short shoots into a long-shoot
    (green) source. -/
theorem bearer_collar_iff_planted_R_succ_G {b r : Nat} (hb_odd : b % 2 = 1) (hb_ge : b ≥ 5) :
    (isLongShootSource b ∧
      ∃ v, ValidDownPath (List.replicate r DownMove.short) (longShootRaw b) v ∧ isVine v) ↔
    (∃ w, ValidDownPath (List.replicate (r + 1) DownMove.short) (sprout b) w ∧
      isLongShootSource w) := by
  constructor
  · intro ⟨⟨_, hb3, _⟩, v, hv_path, hv_odd, hv3⟩
    have hpath := collar_planting_reaches_two_vine_add_one hb_odd hb3 hb_ge rfl hv_path
    refine ⟨2 * v + 1, hpath, ?_⟩
    have hv_ge3 : v ≥ 3 := by omega
    unfold isLongShootSource
    omega
  · intro ⟨w, hpath, hw_odd, hw3, _⟩
    rw [List.replicate_succ] at hpath
    cases hpath with
    | cons hstep hrest =>
      rcases hstep with ⟨_, hsp3, hmid⟩
      have hb3 : b % 3 = 1 := by unfold sprout at hsp3; omega
      have hj_odd : longShootRaw b % 2 = 1 := by unfold longShootRaw; omega
      have hmid_eq : shortShootRaw (sprout b) = 2 * longShootRaw b + 1 := by
        unfold sprout shortShootRaw longShootRaw; omega
      rw [hmid, hmid_eq] at hrest
      obtain ⟨v, hv_eq, hv_odd, hv_path⟩ := shortShoot_run_reflects_two_mul_add_one hj_odd hrest
      refine ⟨⟨hb_odd, hb3, hb_ge⟩, v, hv_path, hv_odd, ?_⟩
      omega

/-- Every marked bearer `139 + 486 * j` is a collar with final red run `r = 1`:
    `139 + 486 j →G 185 + 648 j →R 123 + 432 j` (vine), and its sprout is the
    `R₂G₁R₁` seed `557 + 1944 j`. -/
theorem marked_bearer_is_collar (j : Nat) :
    isLongShootSource (rows877Bearer j) ∧
    longShootRaw (rows877Bearer j) = 185 + 648 * j ∧
    shortShootRaw (185 + 648 * j) = 123 + 432 * j ∧
    isVine (123 + 432 * j) ∧
    sprout (rows877Bearer j) = 557 + 1944 * j := by
  unfold rows877Bearer isLongShootSource longShootRaw shortShootRaw isVine sprout
  refine ⟨⟨by omega, by omega, by omega⟩, by omega, by omega, ⟨by omega, by omega⟩, by omega⟩

/-- The `R₂G₁R₁` stand starting at `557 + 1944 i` has collar `247 + 864 i`,
    green-to-red joint `329 + 1152 i`, and vine `219 + 768 i`. -/
theorem r2g1r1_stand_collar (i : Nat) :
    shortShootRaw (557 + 1944 * i) = 371 + 1296 * i ∧
    shortShootRaw (371 + 1296 * i) = 247 + 864 * i ∧
    isLongShootSource (247 + 864 * i) ∧
    longShootRaw (247 + 864 * i) = 329 + 1152 * i ∧
    shortShootRaw (329 + 1152 * i) = 219 + 768 * i ∧
    isVine (219 + 768 * i) := by
  unfold shortShootRaw isLongShootSource longShootRaw isVine
  refine ⟨by omega, by omega, ⟨by omega, by omega, by omega⟩, by omega, by omega, ⟨by omega, by omega⟩⟩

/-- **Collar-intersection recovery of the 4-step exchange:**
    Intersecting the `R₂G₁R₁` collar family `247 + 864 i` with the marked-bearer
    family `139 + 486 j` holds iff `i = 9 k + 1` and `j = 16 k + 2` for some `k`. -/
theorem r2g1r1_collar_meets_marked_bearer_iff (i j : Nat) :
    247 + 864 * i = rows877Bearer j ↔ ∃ k, i = 9 * k + 1 ∧ j = 16 * k + 2 := by
  unfold rows877Bearer
  constructor
  · intro h
    refine ⟨i / 9, ?_, ?_⟩ <;> omega
  · rintro ⟨k, rfl, rfl⟩
    omega

/-- **Complete pure-limb self-graft sealing of the `R₂G₁R₁` stand:**
    No node on the `R₂G₁R₁` limb for index `i` can plant the seed `557 + 1944 i`
    of the same limb:
    - the collar `247 + 864 i` never equals `139 + 486 i` (in particular `9 k + 1 ≠ 16 k + 2`),
    - the vine `219 + 768 i` plants a green-start seed (`1 mod 3`), never a red-start seed,
    - the three red bearers `557 + 1944 i`, `371 + 1296 i`, `329 + 1152 i` plant vines (`0 mod 3`). -/
theorem r2g1r1_stand_sealed (i : Nat) :
    sprout (247 + 864 * i) ≠ 557 + 1944 * i ∧
    sprout (219 + 768 * i) % 3 = 1 ∧
    isVine (sprout (557 + 1944 * i)) ∧
    isVine (sprout (371 + 1296 * i)) ∧
    isVine (sprout (329 + 1152 * i)) := by
  unfold sprout isVine
  refine ⟨by omega, by omega, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

end LeanStructural
