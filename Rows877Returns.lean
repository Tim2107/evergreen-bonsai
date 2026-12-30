import Rows877Family

/-!
# Rows877Returns

Pure `Nat` formalization (0 sorry, standard axioms only).

Return structure, exchanges, doubling-chain sufficiency, and whorl-group bounds
for the family `877 + 3072 * j` and its reduced sequence `209 + 729 * j`.

* Row 0 (`877`, reduced `209`) reaches `1`. If every positive row connects to a
  smaller row, strong induction connects every row to `1`.
* Because `2` has multiplicative order `486` modulo `729 = 3 ^ 6`, every doubling
  chain `2 ^ k * u` with `3 ∤ u` hits `209 (mod 729)` exactly once every `486`
  doublings. This gives a completely self-contained proof that if every member
  `877 + 3072 * j` reaches `1`, then every positive integer reaches `1`, with no
  outside theorem required.
* Exact linear exchanges between reduced rows:
  - 4-step exchange: `16 k + 2 -> 9 k + 1` (example `1170 -> 658 -> 370 -> 208`),
  - 9-step exchange: `512 k + 267 -> 81 k + 42`, composing directly after the
    4-step exchange on `8192 t + 5026 -> 4608 t + 2827 -> 729 t + 447`,
  - 11-step visit-forcing family `585 + 2048 m -> 209 + 729 m`,
  - branching join: rows `568` (11 steps) and `2557` (10 steps) both land on
    row `202`, which reaches row `0` in `38` steps,
  - first growing exchange at 14 steps: `16384 k + 9550 -> 19683 k + 11473`,
    with the red-run length cutoff `r ≤ 3` shrinking versus `r ≥ 4` growing.
* Bearer `139 + 486 j` steps directly to `209 + 729 j`; row `7` has bearer `3541`
  and whorl group `55, 221, 885, 3541` with vine `885`.
* Every row has infinitely many predecessors whose first return to the reduced
  family lands on that row, and infinitely many rows reach `1` without ever
  returning to the reduced family.
* Ranking whorl groups by their smallest odd member leaves exactly six
  remainders modulo `48` (`7, 15, 27, 31, 39, 43`) where a group can be smaller
  than all its neighbors, yet vines connected to `1` can climb strictly for
  arbitrarily many steps before reaching anything smaller.
-/

namespace LeanStructural

/-! ## Basic definitions and iteration helpers -/

/-- Reduced value of row `j`: `209 + 729 * j`. -/
def rows877Reduced (j : Nat) : Nat := 209 + 729 * j

/-- Bearer marking row `j`: `139 + 486 * j`. -/
def rows877Bearer (j : Nat) : Nat := 139 + 486 * j

/-- A number belongs to the reduced row family. -/
def IsReducedRow (x : Nat) : Prop := ∃ j, x = rows877Reduced j

/-- A number reaches `1` under ordinary steps. -/
def ReachesOne (x : Nat) : Prop := ∃ n, rows877Iterate n x = 1

theorem isReducedRow_iff (x : Nat) :
    IsReducedRow x ↔ x ≥ 209 ∧ x % 729 = 209 := by
  constructor
  · rintro ⟨j, rfl⟩
    unfold rows877Reduced
    omega
  · rintro ⟨hge, hmod⟩
    refine ⟨(x - 209) / 729, ?_⟩
    unfold rows877Reduced
    omega

theorem rows877Iterate_add (m n x : Nat) :
    rows877Iterate (m + n) x = rows877Iterate n (rows877Iterate m x) := by
  induction m generalizing x with
  | zero => simp [rows877Iterate]
  | succ m ih =>
    have h1 : m + 1 + n = (m + n) + 1 := by omega
    rw [h1, rows877Iterate, rows877Iterate, ih]

theorem reachesOne_of_iterate {x y n : Nat}
    (h : rows877Iterate n x = y) (hy : ReachesOne y) : ReachesOne x := by
  rcases hy with ⟨m, hm⟩
  exact ⟨n + m, by rw [rows877Iterate_add, h, hm]⟩

theorem rows877Iterate_one_reachesOne (k : Nat) : ReachesOne (rows877Iterate k 1) := by
  have h12 : ∀ m, rows877Iterate m 1 = 1 ∨ rows877Iterate m 1 = 2 := by
    intro m
    induction m with
    | zero => left; rfl
    | succ m ihm =>
      rw [rows877Iterate_add]
      rcases ihm with h1 | h2
      · right; rw [h1]; decide
      · left; rw [h2]; decide
  rcases h12 k with h1 | h2
  · exact ⟨0, h1⟩
  · exact ⟨1, by rw [h2]; decide⟩

theorem reachesOne_of_reachesOne_src {x y k : Nat}
    (hxy : rows877Iterate k x = y) (hx : ReachesOne x) : ReachesOne y := by
  rcases hx with ⟨n, hn⟩
  by_cases hle : k ≤ n
  · refine ⟨n - k, ?_⟩
    have hadd : k + (n - k) = n := by omega
    have h1 := rows877Iterate_add k (n - k) x
    rw [hadd, hn, hxy] at h1
    exact h1.symm
  · have hadd : n + (k - n) = k := by omega
    have h1 := rows877Iterate_add n (k - n) x
    rw [hadd, hxy, hn] at h1
    rw [h1]
    exact rows877Iterate_one_reachesOne (k - n)

theorem rows877Iterate_two_pow_mul (k u : Nat) :
    rows877Iterate k (2 ^ k * u) = u := by
  induction k with
  | zero => simp [rows877Iterate]
  | succ k ih =>
    have hpow : 2 ^ (k + 1) * u = 2 * (2 ^ k * u) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
    rw [rows877Iterate, hpow, rows877Step_even (by omega)]
    have hdiv : 2 * (2 ^ k * u) / 2 = 2 ^ k * u := by omega
    rw [hdiv]
    exact ih

theorem reachesOne_two_pow (k : Nat) : ReachesOne (2 ^ k) := by
  refine ⟨k, ?_⟩
  have h := rows877Iterate_two_pow_mul k 1
  simp at h
  exact h

theorem reachesOne_of_two_pow_mul {k u : Nat} (h : ReachesOne (2 ^ k * u)) :
    ReachesOne u :=
  reachesOne_of_reachesOne_src (rows877Iterate_two_pow_mul k u) h

/-- Structurally recursive binary-split range checker (kernel-reducible for `decide`). -/
def checkRangeFuel : Nat → (Nat → Bool) → Nat → Nat → Bool
  | 0, _, _, len => len == 0
  | fuel + 1, P, lo, len =>
    match len with
    | 0 => true
    | 1 => P lo
    | n + 2 =>
      let half := (n + 2) / 2
      checkRangeFuel fuel P lo half && checkRangeFuel fuel P (lo + half) (n + 2 - half)

theorem checkRangeFuel_sound (P : Nat → Bool) :
    ∀ fuel lo len, checkRangeFuel fuel P lo len = true →
      ∀ x, lo ≤ x → x < lo + len → P x = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo len h x hlo hhi
    simp [checkRangeFuel] at h
    omega
  | succ fuel ih =>
    intro lo len h x hlo hhi
    match len with
    | 0 => omega
    | 1 =>
      have hxeq : x = lo := by omega
      subst hxeq
      simpa [checkRangeFuel] using h
    | n + 2 =>
      simp only [checkRangeFuel, Bool.and_eq_true] at h
      let half := (n + 2) / 2
      by_cases hx : x < lo + half
      · exact ih lo half h.1 x hlo hx
      · exact ih (lo + half) (n + 2 - half) h.2 x (by omega) (by omega)

/-! ## Row 0 reaches 1 and strong-induction descent -/

theorem rows877_reduced0_reaches_one :
    rows877Iterate 27 (rows877Reduced 0) = 1 := by
  have h1 : rows877Iterate 14 (rows877Reduced 0) = 29 := by decide
  have h2 : rows877Iterate 13 29 = 1 := by decide
  have hadd : (27 : Nat) = 14 + 13 := rfl
  rw [hadd, rows877Iterate_add, h1, h2]

theorem rows877_row0_reaches_one : ReachesOne (rows877Member 0) :=
  reachesOne_of_iterate (rows877_ten_steps 0) ⟨27, rows877_reduced0_reaches_one⟩

/-- If every positive row connects to some smaller row, then every row reaches `1`. -/
theorem rows877_descent_implies_all_rows_reach_one
    (hdescent : ∀ j, 0 < j → ∃ j', j' < j ∧
      (ReachesOne (rows877Reduced j') → ReachesOne (rows877Reduced j))) :
    ∀ j, ReachesOne (rows877Member j) := by
  have hred : ∀ j, ReachesOne (rows877Reduced j) := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      cases j with
      | zero => exact ⟨27, rows877_reduced0_reaches_one⟩
      | succ j =>
        rcases hdescent (j + 1) (by omega) with ⟨j', hlt, himp⟩
        exact himp (ih j' hlt)
  intro j
  exact reachesOne_of_iterate (rows877_ten_steps j) (hred j)

/-! ## Order of 2 modulo 729 and self-contained sufficiency -/

/-- Structurally recursive binary modular power of 2 (kernel-reducible for `decide`). -/
def powMod2Fuel : Nat → Nat → Nat → Nat
  | 0, _, m => 1 % m
  | fuel + 1, k, m =>
    if k = 0 then 1 % m
    else
      let half := powMod2Fuel fuel (k / 2) m
      let sq := (half * half) % m
      if k % 2 = 0 then sq else (2 * sq) % m

theorem powMod2Fuel_eq :
    ∀ fuel k m, k < 2 ^ fuel → powMod2Fuel fuel k m = 2 ^ k % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro k m hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp [powMod2Fuel]
  | succ fuel ih =>
    intro k m hk
    unfold powMod2Fuel
    by_cases hk0 : k = 0
    · rw [ite_eq_left hk0, hk0]
    · rw [ite_eq_right hk0]
      have hdiv : k / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ] at hk; omega
      have hih := ih (k / 2) m hdiv
      have hsq : (2 ^ (k / 2) % m * (2 ^ (k / 2) % m)) % m = 2 ^ (2 * (k / 2)) % m := by
        rw [← Nat.mul_mod, ← Nat.pow_add]
        congr 2; omega
      dsimp only
      rw [hih, hsq]
      by_cases heven : k % 2 = 0
      · rw [ite_eq_left heven]
        have hkeq : 2 * (k / 2) = k := by omega
        rw [hkeq]
      · rw [ite_eq_right heven]
        have hkeq : 2 * (k / 2) + 1 = k := by omega
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        have hpow : 2 * 2 ^ (2 * (k / 2)) = 2 ^ k := by
          conv => rhs; rw [← hkeq]
          rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow]

/-- Modular power of 2 for exponents `k < 1024`. -/
def powMod2 (k m : Nat) : Nat := powMod2Fuel 10 k m

theorem powMod2_eq {k m : Nat} (hk : k < 1024) : powMod2 k m = 2 ^ k % m :=
  powMod2Fuel_eq 10 k m (by omega)

theorem two_pow_486_mod_729 : 2 ^ 486 % 729 = 1 := by
  have h : powMod2 486 729 = 1 := by decide
  rw [powMod2_eq (by omega)] at h
  exact h

theorem two_pow_period_mod_729 (k m : Nat) :
    2 ^ (k + 486 * m) % 729 = 2 ^ k % 729 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : k + 486 * (m + 1) = (k + 486 * m) + 486 := by omega
    rw [h1, Nat.pow_add, Nat.mul_mod, ih, two_pow_486_mod_729, Nat.mul_one, Nat.mod_mod]

theorem noSmallerOrder729_true :
    checkRangeFuel 10 (fun k => decide (powMod2 k 729 ≠ 1)) 1 485 = true := by
  decide

theorem ord_729_two_minimal {k : Nat} (hge : 1 ≤ k) (hlt : k < 486) :
    2 ^ k % 729 ≠ 1 := by
  rw [← powMod2_eq (by omega)]
  have h := checkRangeFuel_sound _ 10 1 485 noSmallerOrder729_true k hge (by omega)
  simpa using h

/-- 3-adic lifting to find `k < 486` with `(2 ^ k * r) % 729 = 209` in 6 steps. -/
def liftStep3 (r k step m : Nat) : Nat :=
  if (powMod2 k m * r) % m = 209 % m then k
  else if (powMod2 (k + step) m * r) % m = 209 % m then k + step
  else k + 2 * step

def findDoublingExp729 (r : Nat) : Nat :=
  let k1 := if r % 3 = 2 then 0 else 1
  let k2 := liftStep3 r k1 2 9
  let k3 := liftStep3 r k2 6 27
  let k4 := liftStep3 r k3 18 81
  let k5 := liftStep3 r k4 54 243
  liftStep3 r k5 162 729

def unitHits209 (r : Nat) : Bool :=
  if r % 3 = 0 then true
  else
    let k := findDoublingExp729 r
    decide (k < 486) && decide ((powMod2 k 729 * r) % 729 = 209)

theorem allUnitsHit209_true : checkRangeFuel 11 unitHits209 0 729 = true := by
  decide

theorem doubling_chain_hits_reduced_exists {u : Nat} (h3 : u % 3 ≠ 0) :
    ∃ k < 486, (2 ^ k * u) % 729 = 209 := by
  have hrlt : u % 729 < 729 := Nat.mod_lt u (by omega)
  have hr3 : (u % 729) % 3 ≠ 0 := by omega
  have h := checkRangeFuel_sound unitHits209 11 0 729 allUnitsHit209_true (u % 729) (by omega) (by omega)
  unfold unitHits209 at h
  rw [ite_eq_right hr3] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  let k := findDoublingExp729 (u % 729)
  have hk : k < 486 := h.1
  have hhit : (powMod2 k 729 * (u % 729)) % 729 = 209 := h.2
  rw [powMod2_eq (by omega)] at hhit
  refine ⟨k, hk, ?_⟩
  rw [Nat.mul_mod]
  exact hhit

theorem doubling_chain_hits_reduced_unique {u k1 k2 : Nat}
    (_h3 : u % 3 ≠ 0) (hk1 : k1 < 486) (hk2 : k2 < 486)
    (h1 : (2 ^ k1 * u) % 729 = 209) (h2 : (2 ^ k2 * u) % 729 = 209) :
    k1 = k2 := by
  have hdiff : ∀ a b, a < b → b < 486 →
      (2 ^ a * u) % 729 = 209 → (2 ^ b * u) % 729 = 209 → False := by
    intro a b hab hb ha hb_eq
    have hsplit : 2 ^ b * u = 2 ^ (b - a) * (2 ^ a * u) := by
      rw [← Nat.mul_assoc, ← Nat.pow_add]
      congr 2; omega
    have hmul : (2 ^ (b - a) * 209) % 729 = 209 := by
      have hsub : (2 ^ (b - a) * ((2 ^ a * u) % 729)) % 729 = (2 ^ (b - a) * (2 ^ a * u)) % 729 := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      rw [ha] at hsub
      rw [hsub, ← hsplit]
      exact hb_eq
    have h209_inv : (209 * 293) % 729 = 1 := by decide
    have hpow1 : 2 ^ (b - a) % 729 = 1 := by
      have hstep : ((2 ^ (b - a) * 209) % 729 * 293) % 729 = (209 * 293) % 729 := by
        rw [hmul]
      rw [h209_inv] at hstep
      have hre : ((2 ^ (b - a) * 209) % 729 * 293) % 729 = (2 ^ (b - a) * (209 * 293)) % 729 := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]
      rw [hre, Nat.mul_mod, h209_inv, Nat.mul_one, Nat.mod_mod] at hstep
      exact hstep
    exact ord_729_two_minimal (by omega) (by omega) hpow1
  by_cases hlt : k1 < k2
  · exact False.elim (hdiff k1 k2 hlt hk2 h1 h2)
  · by_cases hgt : k2 < k1
    · exact False.elim (hdiff k2 k1 hgt hk1 h2 h1)
    · omega

/-- On every doubling chain `2 ^ k * u` with `u ≥ 1` and `3 ∤ u`, a reduced row appears
at a unique residue `k < 486` modulo `486`, and at every `k + 486 * m`. -/
theorem doubling_chain_hits_reduced_every_486 {u : Nat} (hu : u ≥ 1) (h3 : u % 3 ≠ 0) :
    ∃ k < 486,
      (∀ m, IsReducedRow (2 ^ (k + 486 * m) * u)) ∧
      (∀ t < 486, IsReducedRow (2 ^ t * u) → t = k) := by
  rcases doubling_chain_hits_reduced_exists h3 with ⟨k, hk, hhit⟩
  refine ⟨k, hk, ?_, ?_⟩
  · intro m
    rw [isReducedRow_iff]
    have hmod : (2 ^ (k + 486 * m) * u) % 729 = 209 := by
      rw [Nat.mul_mod, two_pow_period_mod_729, ← Nat.mul_mod]
      exact hhit
    have hpos : 2 ^ (k + 486 * m) * u ≥ 1 := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
    exact ⟨by omega, hmod⟩
  · intro t ht hred
    rw [isReducedRow_iff] at hred
    exact doubling_chain_hits_reduced_unique h3 ht hk hred.2 hhit

/-- Self-contained sufficiency without any outside theorem: if every member of
`877 + 3072 * j` reaches `1`, then every positive integer reaches `1`. -/
theorem rows877_sufficiency_without_monks
    (hall : ∀ j, ReachesOne (rows877Member j)) :
    ∀ n, n ≥ 1 → ReachesOne n := by
  have hnot3 : ∀ u, u ≥ 1 → u % 3 ≠ 0 → ReachesOne u := by
    intro u hu h3
    rcases doubling_chain_hits_reduced_exists h3 with ⟨k, _, hhit⟩
    have hpos : 2 ^ k * u ≥ 1 := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
    have hred : IsReducedRow (2 ^ k * u) := (isReducedRow_iff _).2 ⟨by omega, hhit⟩
    rcases hred with ⟨j, hj⟩
    have hmem : ReachesOne (rows877Reduced j) :=
      reachesOne_of_reachesOne_src (rows877_ten_steps j) (hall j)
    rw [← hj] at hmem
    exact reachesOne_of_two_pow_mul hmem
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h3 : n % 3 ≠ 0
    · exact hnot3 n hn h3
    · by_cases heven : n % 2 = 0
      · have hhalf_ge : n / 2 ≥ 1 := by omega
        have hhalf_lt : n / 2 < n := by omega
        have hstep : rows877Iterate 1 n = n / 2 := by
          simp only [rows877Iterate, rows877Step_even heven]
        exact reachesOne_of_iterate hstep (ih (n / 2) hhalf_lt hhalf_ge)
      · have hodd : n % 2 = 1 := by omega
        have hstep : rows877Iterate 1 n = (3 * n + 1) / 2 := by
          simp only [rows877Iterate, rows877Step_odd hodd]
        have hy_ge : (3 * n + 1) / 2 ≥ 1 := by omega
        have hy_not3 : ((3 * n + 1) / 2) % 3 ≠ 0 := by omega
        exact reachesOne_of_iterate hstep (hnot3 ((3 * n + 1) / 2) hy_ge hy_not3)

/-! ## Linear exchanges, branching join, and red-run cutoff -/

/-- The 4-step exchange on reduced rows: `16 k + 2 -> 9 k + 1`. -/
theorem rows877_four_step_exchange (k : Nat) :
    rows877Iterate 4 (rows877Reduced (16 * k + 2)) = rows877Reduced (9 * k + 1) := by
  have s1 : rows877Step (209 + 729 * (16 * k + 2)) = 2501 + 17496 * k := by
    rw [rows877Step_odd (by omega)]; omega
  have s2 : rows877Step (2501 + 17496 * k) = 3752 + 26244 * k := by
    rw [rows877Step_odd (by omega)]; omega
  have s3 : rows877Step (3752 + 26244 * k) = 1876 + 13122 * k := by
    rw [rows877Step_even (by omega)]; omega
  have s4 : rows877Step (1876 + 13122 * k) = 209 + 729 * (9 * k + 1) := by
    rw [rows877Step_even (by omega)]; omega
  simp only [rows877Iterate, rows877Reduced, s1, s2, s3, s4]

/-- Example: row 2 (`1667`) reaches row 1 (`938`) in 4 steps. -/
theorem rows877_row2_to_row1 :
    rows877Iterate 4 (rows877Reduced 2) = rows877Reduced 1 :=
  rows877_four_step_exchange 0

/-- The 4-step chain `1170 -> 658 -> 370 -> 208`. -/
theorem rows877_1170_chain :
    rows877Iterate 4 (rows877Reduced 1170) = rows877Reduced 658 ∧
    rows877Iterate 4 (rows877Reduced 658) = rows877Reduced 370 ∧
    rows877Iterate 4 (rows877Reduced 370) = rows877Reduced 208 :=
  ⟨rows877_four_step_exchange 73, rows877_four_step_exchange 41, rows877_four_step_exchange 23⟩

/-- The second exchange: `512 k + 267 -> 81 k + 42` in 9 steps (`EEOEOOOEE`). -/
theorem rows877_second_exchange (k : Nat) :
    rows877Iterate 9 (rows877Reduced (512 * k + 267)) = rows877Reduced (81 * k + 42) := by
  have s1 : rows877Step (209 + 729 * (512 * k + 267)) = 97426 + 186624 * k := by
    rw [rows877Step_even (by omega)]; omega
  have s2 : rows877Step (97426 + 186624 * k) = 48713 + 93312 * k := by
    rw [rows877Step_even (by omega)]; omega
  have s3 : rows877Step (48713 + 93312 * k) = 73070 + 139968 * k := by
    rw [rows877Step_odd (by omega)]; omega
  have s4 : rows877Step (73070 + 139968 * k) = 36535 + 69984 * k := by
    rw [rows877Step_even (by omega)]; omega
  have s5 : rows877Step (36535 + 69984 * k) = 54803 + 104976 * k := by
    rw [rows877Step_odd (by omega)]; omega
  have s6 : rows877Step (54803 + 104976 * k) = 82205 + 157464 * k := by
    rw [rows877Step_odd (by omega)]; omega
  have s7 : rows877Step (82205 + 157464 * k) = 123308 + 236196 * k := by
    rw [rows877Step_odd (by omega)]; omega
  have s8 : rows877Step (123308 + 236196 * k) = 61654 + 118098 * k := by
    rw [rows877Step_even (by omega)]; omega
  have s9 : rows877Step (61654 + 118098 * k) = 209 + 729 * (81 * k + 42) := by
    rw [rows877Step_even (by omega)]; omega
  simp only [rows877Iterate, rows877Reduced, s1, s2, s3, s4, s5, s6, s7, s8, s9]

/-- Direct composition: the 9-step exchange immediately follows the 4-step exchange. -/
theorem rows877_exchanges_compose (t : Nat) :
    rows877Iterate 4 (rows877Reduced (8192 * t + 5026)) = rows877Reduced (4608 * t + 2827) ∧
    rows877Iterate 9 (rows877Reduced (4608 * t + 2827)) = rows877Reduced (729 * t + 447) := by
  constructor
  · have h := rows877_four_step_exchange (512 * t + 314)
    have h1 : 16 * (512 * t + 314) + 2 = 8192 * t + 5026 := by rw [Nat.mul_add]; omega
    have h2 : 9 * (512 * t + 314) + 1 = 4608 * t + 2827 := by rw [Nat.mul_add]; omega
    rw [h1, h2] at h
    exact h
  · have h := rows877_second_exchange (9 * t + 5)
    have h1 : 512 * (9 * t + 5) + 267 = 4608 * t + 2827 := by rw [Nat.mul_add]; omega
    have h2 : 81 * (9 * t + 5) + 42 = 729 * t + 447 := by rw [Nat.mul_add]; omega
    rw [h1, h2] at h
    exact h

/-- The 11-step sequence (`OEOOOEEOOEE`) forcing a visit to the reduced family. -/
theorem rows877_eleven_step_visit (m : Nat) :
    rows877Iterate 11 (585 + 2048 * m) = rows877Reduced m := by
  have s1 : rows877Step (585 + 2048 * m) = 878 + 3072 * m := by
    rw [rows877Step_odd (by omega)]; omega
  have s2 : rows877Step (878 + 3072 * m) = 439 + 1536 * m := by
    rw [rows877Step_even (by omega)]; omega
  have s3 : rows877Step (439 + 1536 * m) = 659 + 2304 * m := by
    rw [rows877Step_odd (by omega)]; omega
  have s4 : rows877Step (659 + 2304 * m) = 989 + 3456 * m := by
    rw [rows877Step_odd (by omega)]; omega
  have s5 : rows877Step (989 + 3456 * m) = 1484 + 5184 * m := by
    rw [rows877Step_odd (by omega)]; omega
  have s6 : rows877Step (1484 + 5184 * m) = 742 + 2592 * m := by
    rw [rows877Step_even (by omega)]; omega
  have s7 : rows877Step (742 + 2592 * m) = 371 + 1296 * m := by
    rw [rows877Step_even (by omega)]; omega
  have s8 : rows877Step (371 + 1296 * m) = 557 + 1944 * m := by
    rw [rows877Step_odd (by omega)]; omega
  have s9 : rows877Step (557 + 1944 * m) = 836 + 2916 * m := by
    rw [rows877Step_odd (by omega)]; omega
  have s10 : rows877Step (836 + 2916 * m) = 418 + 1458 * m := by
    rw [rows877Step_even (by omega)]; omega
  have s11 : rows877Step (418 + 1458 * m) = 209 + 729 * m := by
    rw [rows877Step_even (by omega)]; omega
  simp only [rows877Iterate, rows877Reduced, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11]

/-- Row family `2048 k + 568 -> 729 k + 202` in 11 steps. -/
theorem rows877_row568_family (k : Nat) :
    rows877Iterate 11 (rows877Reduced (2048 * k + 568)) = rows877Reduced (729 * k + 202) := by
  have h := rows877_eleven_step_visit (729 * k + 202)
  have h1 : 585 + 2048 * (729 * k + 202) = rows877Reduced (2048 * k + 568) := by
    unfold rows877Reduced; omega
  rw [h1] at h
  exact h

/-- Row family `1024 k + 509 -> 81 k + 40` in 10 steps (`EOOEEEEOEO`). -/
theorem rows877_row2557_family (k : Nat) :
    rows877Iterate 10 (rows877Reduced (1024 * k + 509)) = rows877Reduced (81 * k + 40) := by
  have s1 : rows877Step (209 + 729 * (1024 * k + 509)) = 185635 + 373248 * k := by
    rw [rows877Step_even (by omega)]; omega
  have s2 : rows877Step (185635 + 373248 * k) = 278453 + 559872 * k := by
    rw [rows877Step_odd (by omega)]; omega
  have s3 : rows877Step (278453 + 559872 * k) = 417680 + 839808 * k := by
    rw [rows877Step_odd (by omega)]; omega
  have s4 : rows877Step (417680 + 839808 * k) = 208840 + 419904 * k := by
    rw [rows877Step_even (by omega)]; omega
  have s5 : rows877Step (208840 + 419904 * k) = 104420 + 209952 * k := by
    rw [rows877Step_even (by omega)]; omega
  have s6 : rows877Step (104420 + 209952 * k) = 52210 + 104976 * k := by
    rw [rows877Step_even (by omega)]; omega
  have s7 : rows877Step (52210 + 104976 * k) = 26105 + 52488 * k := by
    rw [rows877Step_even (by omega)]; omega
  have s8 : rows877Step (26105 + 52488 * k) = 39158 + 78732 * k := by
    rw [rows877Step_odd (by omega)]; omega
  have s9 : rows877Step (39158 + 78732 * k) = 19579 + 39366 * k := by
    rw [rows877Step_even (by omega)]; omega
  have s10 : rows877Step (19579 + 39366 * k) = 209 + 729 * (81 * k + 40) := by
    rw [rows877Step_odd (by omega)]; omega
  simp only [rows877Iterate, rows877Reduced, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10]

/-- Branching join example: rows `568` and `2557` meet at row `202`, which reaches row `0` in `38` steps. -/
theorem rows877_branching_join_202 :
    rows877Iterate 11 (rows877Reduced 568) = rows877Reduced 202 ∧
    rows877Iterate 10 (rows877Reduced 2557) = rows877Reduced 202 ∧
    rows877Iterate 38 (rows877Reduced 202) = rows877Reduced 0 := by
  refine ⟨rows877_row568_family 0, rows877_row2557_family 2, ?_⟩
  have h1 : rows877Iterate 13 (rows877Reduced 202) = 13124 := by decide
  have h2 : rows877Iterate 13 13124 = 3509 := by decide
  have h3 : rows877Iterate 12 3509 = rows877Reduced 0 := by decide
  have hadd : (38 : Nat) = 13 + (13 + 12) := rfl
  rw [hadd, rows877Iterate_add, h1, rows877Iterate_add, h2, h3]

/-- First growing linear exchange (14 steps, `OOOOEOOOEEOOEE`):
`16384 k + 9550 -> 19683 k + 11473`, strictly increasing the row index for every `k`. -/
theorem rows877_first_growing_exchange (k : Nat) :
    rows877Iterate 14 (rows877Reduced (16384 * k + 9550)) = rows877Reduced (19683 * k + 11473) := by
  have s1 : rows877Step (209 + 729 * (16384 * k + 9550)) = 10443239 + 17915904 * k := by
    rw [rows877Step_odd (by omega)]; omega
  have s2 : rows877Step (10443239 + 17915904 * k) = 15664859 + 26873856 * k := by
    rw [rows877Step_odd (by omega)]; omega
  have s3 : rows877Step (15664859 + 26873856 * k) = 23497289 + 40310784 * k := by
    rw [rows877Step_odd (by omega)]; omega
  have s4 : rows877Step (23497289 + 40310784 * k) = 35245934 + 60466176 * k := by
    rw [rows877Step_odd (by omega)]; omega
  have s5 : rows877Step (35245934 + 60466176 * k) = 17622967 + 30233088 * k := by
    rw [rows877Step_even (by omega)]; omega
  have s6 : rows877Step (17622967 + 30233088 * k) = 26434451 + 45349632 * k := by
    rw [rows877Step_odd (by omega)]; omega
  have s7 : rows877Step (26434451 + 45349632 * k) = 39651677 + 68024448 * k := by
    rw [rows877Step_odd (by omega)]; omega
  have s8 : rows877Step (39651677 + 68024448 * k) = 59477516 + 102036672 * k := by
    rw [rows877Step_odd (by omega)]; omega
  have s9 : rows877Step (59477516 + 102036672 * k) = 29738758 + 51018336 * k := by
    rw [rows877Step_even (by omega)]; omega
  have s10 : rows877Step (29738758 + 51018336 * k) = 14869379 + 25509168 * k := by
    rw [rows877Step_even (by omega)]; omega
  have s11 : rows877Step (14869379 + 25509168 * k) = 22304069 + 38263752 * k := by
    rw [rows877Step_odd (by omega)]; omega
  have s12 : rows877Step (22304069 + 38263752 * k) = 33456104 + 57395628 * k := by
    rw [rows877Step_odd (by omega)]; omega
  have s13 : rows877Step (33456104 + 57395628 * k) = 16728052 + 28697814 * k := by
    rw [rows877Step_even (by omega)]; omega
  have s14 : rows877Step (16728052 + 28697814 * k) = 209 + 729 * (19683 * k + 11473) := by
    rw [rows877Step_even (by omega)]; omega
  simp only [rows877Iterate, rows877Reduced, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14]

/-- Red-run cutoff before `EOOOEEOOEE`: shrinking for `r ≤ 3`, growing for `r ≥ 4`. -/
theorem rows877_red_run_cutoff :
    (∀ r, r ≤ 3 → 3 ^ (r + 5) < 2 ^ (r + 10)) ∧
    (∀ r, r ≥ 4 → 2 ^ (r + 10) < 3 ^ (r + 5)) := by
  constructor
  · intro r hr
    match r with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | r + 4 => omega
  · intro r hr
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 4 := ⟨r - 4, by omega⟩
    have hstep : ∀ n, 2 ^ (n + 14) < 3 ^ (n + 9) := by
      intro n
      induction n with
      | zero => decide
      | succ n ih =>
        have h1 : n + 1 + 14 = (n + 14) + 1 := by omega
        have h2 : n + 1 + 9 = (n + 9) + 1 := by omega
        rw [h1, h2, Nat.pow_succ, Nat.pow_succ]
        have hlt2 : 2 ^ (n + 14) * 2 < 3 ^ (n + 9) * 3 := by omega
        exact hlt2
    have h1 : m + 4 + 10 = m + 14 := by omega
    have h2 : m + 4 + 5 = m + 9 := by omega
    rw [h1, h2]
    exact hstep m

/-! ## Bearer `139 + 486 j` and row 7 whorl group -/

/-- One ordinary step takes the bearer `139 + 486 j` directly to the reduced row `209 + 729 j`. -/
theorem rows877_bearer_step (j : Nat) :
    rows877Step (rows877Bearer j) = rows877Reduced j := by
  unfold rows877Bearer rows877Reduced
  rw [rows877Step_odd (by omega)]
  omega

/-- Row 7 is marked by bearer `3541` and groups whorl members `55, 221, 885, 3541`,
with track root `55` and vine `885`. -/
theorem rows877_row7_group :
    rows877Bearer 7 = 3541 ∧
    sprout 55 = 221 ∧ sprout 221 = 885 ∧ sprout 885 = 3541 ∧
    885 % 3 = 0 ∧ 55 % 8 = 7 := by
  decide

/-! ## Infinite first-return predecessors and infinite non-returning rows -/

/-- `j_dst` is the first return to the reduced family from `j_src`. -/
def FirstReturnTo (j_src j_dst : Nat) : Prop :=
  ∃ s, 1 ≤ s ∧
    rows877Iterate s (rows877Reduced j_src) = rows877Reduced j_dst ∧
    ∀ t, 1 ≤ t → t < s → ¬ IsReducedRow (rows877Iterate t (rows877Reduced j_src))

/-- Row `j` never visits another reduced row after step 0. -/
def NeverReturns (j : Nat) : Prop :=
  ∀ t, 1 ≤ t → ¬ IsReducedRow (rows877Iterate t (rows877Reduced j))

/-- A residue modulo `729` is safe if none of `2 ^ t * r` (`t < 14`) is `209 (mod 729)`. -/
def isSafeMod729 (r : Nat) : Bool :=
  (List.range 14).all (fun t => decide ((powMod2 t 729 * r) % 729 ≠ 209))

/-- Odd number `≡ 1 (mod 3)` whose first 14 doublings avoid `209 (mod 729)`. -/
def SafeOdd (x : Nat) : Prop :=
  x % 2 = 1 ∧ x % 3 = 1 ∧ ∀ t < 14, (2 ^ t * x) % 729 ≠ 209

theorem isSafeMod729_sound (x : Nat) (h : isSafeMod729 (x % 729) = true) :
    ∀ t < 14, (2 ^ t * x) % 729 ≠ 209 := by
  intro t ht
  unfold isSafeMod729 at h
  rw [List.all_eq_true] at h
  have hmem : t ∈ List.range 14 := List.mem_range.2 ht
  have ht' := h t hmem
  simp only [decide_eq_true_eq] at ht'
  rw [powMod2_eq (by omega)] at ht'
  intro heq
  apply ht'
  rw [← Nat.mul_mod]
  exact heq

theorem isSafeMod729_complete (x : Nat) (h : ∀ t < 14, (2 ^ t * x) % 729 ≠ 209) :
    isSafeMod729 (x % 729) = true := by
  unfold isSafeMod729
  rw [List.all_eq_true]
  intro t hmem
  have ht : t < 14 := List.mem_range.1 hmem
  simp only [decide_eq_true_eq]
  rw [powMod2_eq (by omega)]
  intro heq
  apply h t ht
  rw [Nat.mul_mod]
  exact heq

/-- Choose `e ∈ [4, 6, 8, 10, 12, 14]` taking a safe residue mod `2187` to a safe residue. -/
def chooseSafeExp (r : Nat) : Nat :=
  let cands := [4, 6, 8, 10, 12, 14]
  match cands.find? (fun e =>
    let y := (2 ^ e * r - 1) / 3
    decide (y % 3 = 1) && isSafeMod729 (y % 729)) with
  | some e => e
  | none => 4

def safeStepOk (r : Nat) : Bool :=
  if r % 3 = 1 && isSafeMod729 (r % 729) then
    let e := chooseSafeExp r
    let y := (2 ^ e * r - 1) / 3
    decide (e ∈ [4, 6, 8, 10, 12, 14]) && decide (y % 3 = 1) && isSafeMod729 (y % 729)
  else true

theorem allSafeStepOk_true : checkRangeFuel 13 safeStepOk 0 2187 = true := by
  decide

theorem even_pow2_sub_one_div_three {x e : Nat} (hx1 : x % 3 = 1) (_hxge : x ≥ 1)
    (he : e ∈ [4, 6, 8, 10, 12, 14]) :
    3 * ((2 ^ e * x - 1) / 3) + 1 = 2 ^ e * x := by
  have hmod : 2 ^ e % 3 = 1 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hmul : (2 ^ e * x) % 3 = 1 := by
    rw [Nat.mul_mod, hmod, hx1]
  have hpos : 2 ^ e * x ≥ 1 := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  omega

/-- One inverse step from a `SafeOdd` number to a strictly larger `SafeOdd` number,
avoiding `IsReducedRow` on all intermediate nodes. -/
theorem safeOdd_predecessor {x : Nat} (hx : SafeOdd x) :
    ∃ y e, e ≥ 4 ∧ e ≤ 14 ∧ y > x ∧ SafeOdd y ∧
      rows877Iterate e y = x ∧
      ∀ t, t < e → ¬ IsReducedRow (rows877Iterate t y) := by
  rcases hx with ⟨hxodd, hx3, hxsafe⟩
  have hxge : x ≥ 1 := by omega
  have hrlt : x % 2187 < 2187 := Nat.mod_lt x (by omega)
  have hr3 : (x % 2187) % 3 = 1 := by omega
  have hrsafe_b : isSafeMod729 ((x % 2187) % 729) = true := by
    have hmod : (x % 2187) % 729 = x % 729 := by omega
    rw [hmod]
    exact isSafeMod729_complete x hxsafe
  have hok := checkRangeFuel_sound safeStepOk 13 0 2187 allSafeStepOk_true (x % 2187) (by omega) (by omega)
  unfold safeStepOk at hok
  have hcond : (decide ((x % 2187) % 3 = 1) && isSafeMod729 ((x % 2187) % 729)) = true := by
    rw [decide_eq_true hr3, hrsafe_b]; rfl
  rw [ite_eq_left hcond] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  let e := chooseSafeExp (x % 2187)
  let y := (2 ^ e * x - 1) / 3
  have he_mem : e ∈ [4, 6, 8, 10, 12, 14] := hok.1.1
  have he_cases : e = 4 ∨ e = 6 ∨ e = 8 ∨ e = 10 ∨ e = 12 ∨ e = 14 := by
    simpa [List.mem_cons, List.not_mem_nil] using he_mem
  have he_bounds : e ≥ 4 ∧ e ≤ 14 := by
    rcases he_cases with h | h | h | h | h | h <;> rw [h] <;> omega
  have he2 : 2 ^ e ≥ 16 := by
    rcases he_cases with h | h | h | h | h | h <;> rw [h] <;> decide
  have h3y : 3 * y + 1 = 2 ^ e * x := even_pow2_sub_one_div_three hx3 hxge he_mem
  have hy_odd : y % 2 = 1 := by
    have hdiv2 : (2 ^ e * x) % 2 = 0 := by
      have : 2 ^ e = 2 * 2 ^ (e - 1) := by
        have h1 : e = (e - 1) + 1 := by omega
        conv => lhs; rw [h1, Nat.pow_succ, Nat.mul_comm]
      rw [this, Nat.mul_assoc]; omega
    omega
  have hy_gt : y > x := by
    have : 2 ^ e * x ≥ 16 * x := Nat.mul_le_mul_right x he2
    omega
  have hy_mod729 : y % 729 = ((2 ^ e * (x % 2187) - 1) / 3) % 729 := by
    have hq : x = 2187 * (x / 2187) + x % 2187 := (Nat.div_add_mod x 2187).symm
    have h3r : 3 * ((2 ^ e * (x % 2187) - 1) / 3) + 1 = 2 ^ e * (x % 2187) :=
      even_pow2_sub_one_div_three hr3 (by omega) he_mem
    have hdiff : 3 * y = 3 * ((2 ^ e * (x % 2187) - 1) / 3) + 3 * (729 * (2 ^ e * (x / 2187))) := by
      have : 2 ^ e * x = 2 ^ e * (x % 2187) + 2187 * (2 ^ e * (x / 2187)) := by
        conv => lhs; rw [hq]
        rw [Nat.mul_add]
        have : 2 ^ e * (2187 * (x / 2187)) = 2187 * (2 ^ e * (x / 2187)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ e) 2187, Nat.mul_assoc]
        omega
      omega
    have hy_eq : y = (2 ^ e * (x % 2187) - 1) / 3 + 729 * (2 ^ e * (x / 2187)) := by omega
    rw [hy_eq]
    omega
  have hy3 : y % 3 = 1 := by
    have h1 : ((2 ^ e * (x % 2187) - 1) / 3) % 3 = 1 := hok.1.2
    omega
  have hysafe : ∀ t < 14, (2 ^ t * y) % 729 ≠ 209 := by
    apply isSafeMod729_sound y
    rw [hy_mod729]
    exact hok.2
  have hstep1 : rows877Step y = 2 ^ (e - 1) * x := by
    rw [rows877Step_odd hy_odd, h3y]
    have hpow : 2 ^ e = 2 * 2 ^ (e - 1) := by
      have h1 : e = (e - 1) + 1 := by omega
      conv => lhs; rw [h1, Nat.pow_succ, Nat.mul_comm]
    rw [hpow, Nat.mul_assoc]
    omega
  have hiter : rows877Iterate e y = x := by
    have h1 : e = (e - 1) + 1 := by omega
    conv => lhs; rw [h1, Nat.add_comm, rows877Iterate_add]
    simp only [rows877Iterate, hstep1]
    exact rows877Iterate_two_pow_mul (e - 1) x
  have havoid : ∀ t, t < e → ¬ IsReducedRow (rows877Iterate t y) := by
    intro t ht hred
    rw [isReducedRow_iff] at hred
    cases t with
    | zero =>
      simp only [rows877Iterate] at hred
      omega
    | succ t =>
      have hnode : rows877Iterate (t + 1) y = 2 ^ (e - 1 - t) * x := by
        have h1 : t + 1 = 1 + t := by omega
        rw [h1, rows877Iterate_add]
        simp only [rows877Iterate, hstep1]
        have hsplit : 2 ^ (e - 1) * x = 2 ^ t * (2 ^ (e - 1 - t) * x) := by
          rw [← Nat.mul_assoc, ← Nat.pow_add]
          congr 2; omega
        rw [hsplit]
        exact rows877Iterate_two_pow_mul t (2 ^ (e - 1 - t) * x)
      rw [hnode] at hred
      exact hxsafe (e - 1 - t) (by omega) hred.2
  exact ⟨y, e, he_bounds.1, he_bounds.2, hy_gt, ⟨hy_odd, hy3, hysafe⟩, hiter, havoid⟩

/-- Iterating `safeOdd_predecessor` yields arbitrarily large `SafeOdd` predecessors
whose path to `x0` avoids `IsReducedRow` at every step before `x0`. -/
theorem safeOdd_chain {x0 : Nat} (hx0 : SafeOdd x0) :
    ∀ N, ∃ u s, u ≥ N ∧ SafeOdd u ∧
      rows877Iterate s u = x0 ∧
      ∀ t, t < s → ¬ IsReducedRow (rows877Iterate t u) := by
  intro N
  induction N with
  | zero =>
    exact ⟨x0, 0, by omega, hx0, rfl, fun t ht => by omega⟩
  | succ N ih =>
    rcases ih with ⟨u, s, huN, huSafe, hiter, havoid⟩
    rcases safeOdd_predecessor huSafe with ⟨y, e, _, _, hygt, hySafe, hyiter, hyavoid⟩
    refine ⟨y, e + s, by omega, hySafe, ?_, ?_⟩
    · rw [rows877Iterate_add, hyiter, hiter]
    · intro t ht
      by_cases hte : t < e
      · exact hyavoid t hte
      · have hsplit : t = e + (t - e) := by omega
        rw [hsplit, rows877Iterate_add, hyiter]
        exact havoid (t - e) (by omega)

/-- Lifting a `SafeOdd` number `u` to the first reduced row on its doubling chain. -/
theorem safeOdd_lift_to_reduced {u : Nat} (hu : SafeOdd u) :
    ∃ j k, 1 ≤ k ∧ k < 486 ∧ rows877Reduced j = 2 ^ k * u ∧
      rows877Iterate k (rows877Reduced j) = u ∧
      ∀ t, 1 ≤ t → t < k → ¬ IsReducedRow (rows877Iterate t (rows877Reduced j)) := by
  rcases hu with ⟨huodd, hu3, _⟩
  have hnot3 : u % 3 ≠ 0 := by omega
  rcases doubling_chain_hits_reduced_exists hnot3 with ⟨k, hk, hhit⟩
  have hk1 : 1 ≤ k := by
    by_cases hk0 : k = 0
    · subst hk0; simp at hhit; omega
    · omega
  have hpos : 2 ^ k * u ≥ 1 := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  have hred : IsReducedRow (2 ^ k * u) := (isReducedRow_iff _).2 ⟨by omega, hhit⟩
  rcases hred with ⟨j, hj⟩
  refine ⟨j, k, hk1, hk, hj.symm, ?_, ?_⟩
  · rw [← hj]
    exact rows877Iterate_two_pow_mul k u
  · intro t ht1 htk htr
    rw [← hj] at htr
    have hsplit : 2 ^ k * u = 2 ^ t * (2 ^ (k - t) * u) := by
      rw [← Nat.mul_assoc, ← Nat.pow_add]
      congr 2; omega
    rw [hsplit, rows877Iterate_two_pow_mul] at htr
    rw [isReducedRow_iff] at htr
    have heq := doubling_chain_hits_reduced_unique hnot3 (by omega) hk htr.2 hhit
    omega

/-- Infinitely many rows reach `1` without ever returning to the reduced family. -/
theorem rows877_infinitely_many_non_returning_rows :
    ∀ N, ∃ j ≥ N, ReachesOne (rows877Reduced j) ∧ NeverReturns j := by
  have h1safe : SafeOdd 1 := by
    refine ⟨by omega, by omega, ?_⟩
    exact isSafeMod729_sound 1 (by decide)
  intro N
  rcases safeOdd_chain h1safe (209 + 729 * N) with ⟨u, s, huN, huSafe, hiter, havoid⟩
  rcases safeOdd_lift_to_reduced huSafe with ⟨j, k, hk1, _, hj_eq, hj_iter, hj_avoid⟩
  have hjN : j ≥ N := by
    have h2k : 2 ^ k ≥ 2 := by
      have : k = (k - 1) + 1 := by omega
      rw [this, Nat.pow_succ]
      have := Nat.pow_pos (a := 2) (n := k - 1) (by omega)
      omega
    have hmul : 2 ^ k * u ≥ 2 * u := Nat.mul_le_mul_right u h2k
    unfold rows877Reduced at hj_eq
    omega
  refine ⟨j, hjN, ⟨k + s, by rw [rows877Iterate_add, hj_iter, hiter]⟩, ?_⟩
  intro t ht1
  by_cases htk : t < k
  · exact hj_avoid t ht1 htk
  · by_cases htks : t < k + s
    · have hsplit : t = k + (t - k) := by omega
      rw [hsplit, rows877Iterate_add, hj_iter]
      exact havoid (t - k) (by omega)
    · have hsplit : t = (k + s) + (t - (k + s)) := by omega
      rw [hsplit, rows877Iterate_add, rows877Iterate_add, hj_iter, hiter]
      have h12 : ∀ m, rows877Iterate m 1 = 1 ∨ rows877Iterate m 1 = 2 := by
        intro m
        induction m with
        | zero => left; rfl
        | succ m ihm =>
          rw [rows877Iterate_add]
          rcases ihm with h1 | h2
          · right; rw [h1]; decide
          · left; rw [h2]; decide
      intro hred
      rw [isReducedRow_iff] at hred
      rcases h12 (t - (k + s)) with h1 | h2 <;> omega

/-- Every row `j_dst` has infinitely many predecessors whose first return lands on `j_dst`. -/
theorem rows877_infinitely_many_first_return_predecessors (j_dst : Nat) :
    ∀ N, ∃ j_src ≥ N, FirstReturnTo j_src j_dst := by
  have hb_safe : SafeOdd (rows877Bearer j_dst) := by
    refine ⟨by unfold rows877Bearer; omega, by unfold rows877Bearer; omega, ?_⟩
    apply isSafeMod729_sound
    have hmod : rows877Bearer j_dst % 729 = 139 ∨
                rows877Bearer j_dst % 729 = 625 ∨
                rows877Bearer j_dst % 729 = 382 := by
      unfold rows877Bearer; omega
    rcases hmod with h | h | h <;> rw [h] <;> decide
  intro N
  rcases safeOdd_chain hb_safe (209 + 729 * N) with ⟨u, s, huN, huSafe, hiter, havoid⟩
  rcases safeOdd_lift_to_reduced huSafe with ⟨j_src, k, hk1, _, hj_eq, hj_iter, hj_avoid⟩
  have hjN : j_src ≥ N := by
    have h2k : 2 ^ k ≥ 2 := by
      have : k = (k - 1) + 1 := by omega
      rw [this, Nat.pow_succ]
      have := Nat.pow_pos (a := 2) (n := k - 1) (by omega)
      omega
    have hmul : 2 ^ k * u ≥ 2 * u := Nat.mul_le_mul_right u h2k
    unfold rows877Reduced at hj_eq
    omega
  refine ⟨j_src, hjN, k + s + 1, by omega, ?_, ?_⟩
  · rw [rows877Iterate_add, rows877Iterate_add, hj_iter, hiter]
    simp only [rows877Iterate]
    exact rows877_bearer_step j_dst
  · intro t ht1 hts
    by_cases htk : t < k
    · exact hj_avoid t ht1 htk
    · by_cases htks : t < k + s
      · have hsplit : t = k + (t - k) := by omega
        rw [hsplit, rows877Iterate_add, hj_iter]
        exact havoid (t - k) (by omega)
      · have hteq : t = k + s := by omega
        rw [hteq, rows877Iterate_add, hj_iter, hiter]
        intro hred
        rw [isReducedRow_iff] at hred
        unfold rows877Bearer at hred
        omega

/-! ## Six local-minimum remainders modulo 48 and arbitrarily long climbing vines -/

/-- Ranking whorl groups by their smallest odd member `m` (`m % 8 ≠ 5`) leaves
exactly six remainders modulo `48` where `m` has neither a smaller parent,
nor a parent whorl root smaller than `m`, nor a smaller short-shoot child. -/
theorem whorl_local_min_mod48_iff (m : Nat) (hodd : m % 2 = 1) (hroot : m % 8 ≠ 5) :
    (m % 4 = 3 ∧ m % 3 ≠ 2 ∧ ((3 * m + 1) / 2) % 8 ≠ 5) ↔
    m % 48 ∈ [7, 15, 27, 31, 39, 43] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- Whenever `m ≥ 3` fails one of the three local-minimum conditions, it has a strictly
smaller odd neighbor: its parent `(3 m + 1) / 4`, its parent's whorl root
`((3 m + 1) / 2 - 1) / 4`, or its short-shoot child `(2 m - 1) / 3`. -/
theorem whorl_smaller_neighbor_outside_six (m : Nat) (hm : m ≥ 3)
    (hodd : m % 2 = 1) (hroot : m % 8 ≠ 5)
    (hnot : m % 48 ∉ [7, 15, 27, 31, 39, 43]) :
    (m % 4 = 1 ∧ (3 * m + 1) / 4 < m) ∨
    (m % 3 = 2 ∧ (2 * m - 1) / 3 < m) ∨
    (m % 4 = 3 ∧ ((3 * m + 1) / 2) % 8 = 5 ∧ (((3 * m + 1) / 2) - 1) / 4 < m) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hnot
  omega

theorem four_pow_mod_three (k : Nat) : 4 ^ k % 3 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

/-- Elementary lifting-the-exponent lemma:
`2 ^ (3 ^ L) + 1 = 3 ^ (L + 1) * q` with `q % 3 = 1`. -/
theorem two_pow_three_pow_add_one_exact (L : Nat) :
    ∃ q, 2 ^ (3 ^ L) + 1 = 3 ^ (L + 1) * q ∧ q % 3 = 1 := by
  induction L with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ L ih =>
    rcases ih with ⟨q, hq, hq3⟩
    have hpow : 2 ^ (3 ^ (L + 1)) = (2 ^ (3 ^ L)) ^ 3 := by
      rw [Nat.pow_succ, Nat.pow_mul]
    rw [hpow]
    let x := 2 ^ (3 ^ L)
    have hfactor : x ^ 3 + 1 = (x + 1) * (x * x - x + 1) := by
      have hxge : x ≥ 1 := Nat.pow_pos (by omega)
      have hx2 : x * x ≥ x := Nat.le_mul_of_pos_right x hxge
      have h1 : (x + 1) * (x * x - x + 1) + (x + 1) * x = (x + 1) * (x * x + 1) := by
        rw [← Nat.mul_add]; congr 1; omega
      have h2 : (x + 1) * (x * x + 1) = x ^ 3 + 1 + (x + 1) * x := by
        have hx3 : x ^ 3 = x * (x * x) := by
          rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one, Nat.mul_assoc]
        have hx1 : (x + 1) * x = x * x + x := by rw [Nat.add_mul, Nat.one_mul]
        rw [hx3, hx1, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      omega
    have hxmod9 : (x * x - x + 1) % 9 = 3 := by
      cases L with
      | zero =>
        change (2 * 2 - 2 + 1) % 9 = 3
        decide
      | succ m =>
        have h9dvd : 9 ∣ 3 ^ (m + 2) := ⟨3 ^ m, by rw [Nat.pow_succ, Nat.pow_succ]; omega⟩
        have h9x : 9 ∣ x + 1 := Nat.dvd_trans h9dvd ⟨q, hq⟩
        rcases h9x with ⟨s, hs⟩
        have hxge : x ≥ 1 := Nat.pow_pos (by omega)
        have hs1 : s ≥ 1 := by omega
        have hx2 : x * x ≥ x := Nat.le_mul_of_pos_right x hxge
        have h1 : x * x + 1 + 2 * x = (x + 1) * (x + 1) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
        have h2 : (x + 1) * (x + 1) = 81 * (s * s) := by
          rw [hs, Nat.mul_assoc 9 s, ← Nat.mul_assoc s 9 s, Nat.mul_comm s 9,
              Nat.mul_assoc 9 s s, ← Nat.mul_assoc 9 9]
        have h3 : 9 * (s * s) ≥ 3 * s := by
          have : s * s ≥ s := Nat.le_mul_of_pos_right s hs1
          omega
        have hquad : x * x - x + 1 = 9 * (9 * (s * s) - 3 * s) + 3 := by omega
        rw [hquad]; omega
    refine ⟨q * ((x * x - x + 1) / 3), ?_, ?_⟩
    · rw [hfactor, hq]
      have h3r : x * x - x + 1 = 3 * ((x * x - x + 1) / 3) := by omega
      conv => lhs; rhs; rw [h3r]
      rw [Nat.mul_assoc, ← Nat.mul_assoc q 3, Nat.mul_comm q 3, Nat.mul_assoc 3 q,
          ← Nat.mul_assoc (3 ^ (L + 1)) 3, ← Nat.pow_succ 3 (L + 1)]
    · have hr3 : ((x * x - x + 1) / 3) % 3 = 1 := by omega
      rw [Nat.mul_mod, hq3, hr3]

/-- `L` consecutive short shoots from `2 ^ L * a - 1` reach `3 ^ L * a - 1`. -/
theorem pure_red_run_iterate (L a : Nat) (ha : a ≥ 1) :
    ∀ t ≤ L, rows877Iterate t (2 ^ L * a - 1) = 3 ^ t * 2 ^ (L - t) * a - 1 := by
  intro t
  induction t with
  | zero => intro _; simp [rows877Iterate]
  | succ t ih =>
    intro hle
    have hprev := ih (by omega)
    rw [rows877Iterate_add, hprev]
    simp only [rows877Iterate]
    have hpow : 2 ^ (L - t) = 2 * 2 ^ (L - (t + 1)) := by
      have heq : L - t = (L - (t + 1)) + 1 := by omega
      rw [heq, Nat.pow_succ, Nat.mul_comm]
    have hpos : 3 ^ t * 2 ^ (L - (t + 1)) * a ≥ 1 :=
      Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))) (by omega)
    have heven_part : 3 ^ t * 2 ^ (L - t) * a = 2 * (3 ^ t * 2 ^ (L - (t + 1)) * a) := by
      rw [hpow]
      rw [← Nat.mul_assoc (3 ^ t) 2, Nat.mul_comm (3 ^ t) 2, Nat.mul_assoc 2, Nat.mul_assoc 2]
    rw [heven_part, rows877Step_odd (by omega)]
    have h3pow : 3 ^ (t + 1) * 2 ^ (L - (t + 1)) * a = 3 * (3 ^ t * 2 ^ (L - (t + 1)) * a) := by
      rw [Nat.pow_succ, Nat.mul_comm (3 ^ t) 3, Nat.mul_assoc 3, Nat.mul_assoc 3]
    rw [h3pow]
    omega

/-- For every even `L = 2 k ≥ 4`, there is a vine `v0` connected to `1` whose
forward path climbs strictly for `L` consecutive short shoots, staying at
track roots (`7 mod 8`) for at least `L - 2` steps before reaching `2 ^ (3 ^ (L - 1))`. -/
theorem climbing_vine_connected_to_one (k : Nat) (hk : k ≥ 2) :
    ∃ v0,
      v0 % 3 = 0 ∧
      v0 % 48 = 15 ∧
      ReachesOne v0 ∧
      (∀ t < 2 * k, rows877Iterate t v0 < rows877Iterate (t + 1) v0) ∧
      (∀ t ≤ 2 * k - 3, rows877Iterate t v0 % 8 = 7) := by
  let L := 2 * k
  let M := 3 ^ (L - 1)
  rcases two_pow_three_pow_add_one_exact (L - 1) with ⟨a, ha_eq, ha_mod3⟩
  have hL : (L - 1) + 1 = L := by omega
  rw [hL] at ha_eq
  have ha_ge : a ≥ 1 := by omega
  let v0 := 2 ^ L * a - 1
  have hv0_16 : v0 % 16 = 15 := by
    have hpow16 : 2 ^ L = 16 * 2 ^ (L - 4) := by
      have h1 : L = (L - 4) + 4 := by omega
      rw [h1, Nat.pow_add, Nat.mul_comm]; rfl
    have hpos : 2 ^ (L - 4) * a ≥ 1 := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
    have hv : v0 = 16 * (2 ^ (L - 4) * a) - 1 := by
      show 2 ^ L * a - 1 = 16 * (2 ^ (L - 4) * a) - 1
      rw [hpow16, Nat.mul_assoc]
    rw [hv]; omega
  have hv0_3 : v0 % 3 = 0 := by
    have h2L : 2 ^ L % 3 = 1 := by
      have h4 : 2 ^ L = 4 ^ k := by
        show 2 ^ (2 * k) = 4 ^ k
        rw [Nat.pow_mul]
      rw [h4]
      exact four_pow_mod_three k
    have hmul : (2 ^ L * a) % 3 = 1 := by rw [Nat.mul_mod, h2L, ha_mod3]
    have hpos : 2 ^ L * a ≥ 1 := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
    show (2 ^ L * a - 1) % 3 = 0
    omega
  have hv0_48 : v0 % 48 = 15 := by omega
  have hrun := pure_red_run_iterate L a ha_ge
  have hreach : ReachesOne v0 := by
    have hL_eq : rows877Iterate L v0 = 2 ^ M := by
      rw [hrun L (Nat.le_refl L)]
      simp only [Nat.sub_self, Nat.pow_zero, Nat.mul_one]
      have h3a : 3 ^ L * a = 2 ^ M + 1 := ha_eq.symm
      rw [h3a]
      exact Nat.add_sub_cancel (2 ^ M) 1
    exact reachesOne_of_iterate hL_eq (reachesOne_two_pow M)
  refine ⟨v0, hv0_3, hv0_48, hreach, ?_, ?_⟩
  · intro t ht
    rw [hrun t (by omega), hrun (t + 1) (by omega)]
    have hpow : 2 ^ (L - t) = 2 * 2 ^ (L - (t + 1)) := by
      have heq : L - t = (L - (t + 1)) + 1 := by omega
      rw [heq, Nat.pow_succ, Nat.mul_comm]
    have hpos : 3 ^ t * 2 ^ (L - (t + 1)) * a ≥ 1 :=
      Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))) (by omega)
    have h1 : 3 ^ t * 2 ^ (L - t) * a = 2 * (3 ^ t * 2 ^ (L - (t + 1)) * a) := by
      rw [hpow, ← Nat.mul_assoc (3 ^ t) 2, Nat.mul_comm (3 ^ t) 2, Nat.mul_assoc 2, Nat.mul_assoc 2]
    have h2 : 3 ^ (t + 1) * 2 ^ (L - (t + 1)) * a = 3 * (3 ^ t * 2 ^ (L - (t + 1)) * a) := by
      rw [Nat.pow_succ, Nat.mul_comm (3 ^ t) 3, Nat.mul_assoc 3, Nat.mul_assoc 3]
    rw [h1, h2]
    omega
  · intro t ht
    rw [hrun t (by omega)]
    have hpow8 : 2 ^ (L - t) = 8 * 2 ^ (L - t - 3) := by
      have h1 : L - t = (L - t - 3) + 3 := by omega
      rw [h1, Nat.pow_add, Nat.mul_comm]; rfl
    have hpos : 3 ^ t * 2 ^ (L - t - 3) * a ≥ 1 :=
      Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))) (by omega)
    have heq : 3 ^ t * 2 ^ (L - t) * a = 8 * (3 ^ t * 2 ^ (L - t - 3) * a) := by
      rw [hpow8, ← Nat.mul_assoc (3 ^ t) 8, Nat.mul_comm (3 ^ t) 8, Nat.mul_assoc 8, Nat.mul_assoc 8]
    rw [heq]
    omega

end LeanStructural
