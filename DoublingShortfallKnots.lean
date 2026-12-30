import JointPassageOrder

/-!
# DoublingShortfallKnots

Pure Nat formalization (0 sorry, standard axioms only).

* A sinus axil arrives by a short shoot and takes a long shoot.
* A crest axil arrives by a long shoot and takes a short shoot.
* A green knot is the segment sprout after a sinus and the crest axil after it:
  short shoot, long shoot into the node, then a short shoot out.
* A red knot is the segment sprout after a crest and the sinus axil after it:
  long shoot, short shoot into the node, then a long shoot out.

On a closed route, a cut sits immediately before a shoot. Each shoot is counted
together with the plantings that follow it before the next shoot.
-/

namespace LeanStructural

/-! ## Combined steps and residues -/

theorem combined_shoot_planting {a x z p : Nat} (h : 3 * z + 1 = a * x) :
    3 * plantingIter p z + 1 = 4 ^ p * a * x := by
  rw [plantingIter_formula, h]
  ac_rfl

theorem combined_short_shoot {x z p : Nat} (h : 3 * z + 1 = 2 * x) :
    3 * plantingIter p z + 1 = 2 ^ (1 + 2 * p) * x := by
  rw [combined_shoot_planting h, four_pow_eq_two_pow_two_mul, Nat.pow_add]
  simp [Nat.mul_comm]

theorem combined_long_shoot {x z p : Nat} (h : 3 * z + 1 = 4 * x) :
    3 * plantingIter p z + 1 = 2 ^ (2 + 2 * p) * x := by
  rw [combined_shoot_planting h, four_pow_eq_two_pow_two_mul, Nat.pow_add]
  simp [Nat.mul_comm]

theorem two_pow_split_mod {n k : Nat} (h : k ≤ n) :
    ∃ q, 2 ^ n = 2 ^ k * q := by
  refine ⟨2 ^ (n - k), ?_⟩
  rw [← Nat.pow_add]
  congr 1
  omega

theorem power_two_times_odd_mod_four {e x : Nat} (he : 2 ≤ e) :
    (2 ^ e * x) % 4 = 0 := by
  obtain ⟨q, hq⟩ := two_pow_split_mod he
  rw [hq, Nat.mul_assoc]
  simp

/-- After a combined step, the output tells what the step was. -/
theorem combined_one_output_mod_four {x z : Nat} (h : 3 * z + 1 = 2 ^ 1 * x)
    (hx : x % 2 = 1) : z % 4 = 3 := by
  simp at h
  omega

theorem combined_two_output_mod_eight {x z : Nat} (h : 3 * z + 1 = 2 ^ 2 * x)
    (hx : x % 2 = 1) : z % 8 = 1 := by
  simp at h
  omega

theorem combined_planted_output_mod_eight {e x z : Nat} (he : 3 ≤ e)
    (h : 3 * z + 1 = 2 ^ e * x) : z % 8 = 5 := by
  obtain ⟨q, hq⟩ := two_pow_split_mod he
  rw [hq, Nat.mul_assoc] at h
  have : 2 ^ 3 = 8 := rfl
  rw [this] at h
  omega

theorem combined_predecessor_classification {e x z : Nat} (he : 1 ≤ e)
    (hx : x % 2 = 1) (h : 3 * z + 1 = 2 ^ e * x) :
    (z % 4 = 3 → e = 1) ∧
    (z % 8 = 1 → e = 2) ∧
    (z % 8 = 5 → 3 ≤ e) := by
  by_cases h1 : e = 1
  · subst h1
    have := combined_one_output_mod_four h hx
    omega
  · by_cases h2 : e = 2
    · subst h2
      have := combined_two_output_mod_eight h hx
      omega
    · have h3 : 3 ≤ e := by omega
      have := combined_planted_output_mod_eight h3 h
      omega

/-! ## Green and red knots -/

/-- A green knot: a sinus axil is reached by a short shoot, the long shoot from
    the sinus reaches the knot, and the knot is a crest axil taking a short shoot.
    Both preceding shoots are free of plantings. -/
def GreenKnot (k : Nat) : Prop :=
  k % 2 = 1 ∧ k % 3 = 2 ∧
  ∃ sinus axilBefore, 3 * sinus + 1 = 2 * axilBefore ∧ 3 * k + 1 = 4 * sinus ∧
    axilBefore % 2 = 1

/-- A red knot: a crest axil is reached by a long shoot, the short shoot from
    the crest reaches the knot, and the knot is a sinus axil taking a long shoot. -/
def RedKnot (k : Nat) : Prop :=
  k % 2 = 1 ∧ k % 3 = 1 ∧
  ∃ crest axilBefore, 3 * crest + 1 = 4 * axilBefore ∧ 3 * k + 1 = 2 * crest ∧
    axilBefore % 2 = 1

theorem green_knot_iff (k : Nat) : GreenKnot k ↔ k % 48 = 41 := by
  constructor
  · rintro ⟨ho, ht, s, a, hs, hk, ha⟩
    have hs4 : s % 4 = 3 := by omega
    have hk8 : k % 8 = 1 := by omega
    omega
  · intro h
    have hd := Nat.div_add_mod k 48
    refine ⟨by omega, by omega, (3 * k + 1) / 4, (3 * ((3 * k + 1) / 4) + 1) / 2, ?_, ?_, ?_⟩
    all_goals omega

theorem red_knot_iff (k : Nat) : RedKnot k ↔ k % 48 = 43 := by
  constructor
  · rintro ⟨ho, ht, c, a, hc, hk, ha⟩
    omega
  · intro h
    have hd := Nat.div_add_mod k 48
    refine ⟨by omega, by omega, (3 * k + 1) / 2, (3 * ((3 * k + 1) / 2) + 1) / 4, ?_, ?_, ?_⟩
    all_goals omega

/-- Paired knots are two apart. -/
theorem paired_knots (j : Nat) :
    GreenKnot (41 + 48 * j) ∧ RedKnot (43 + 48 * j) ∧
    (43 + 48 * j) - (41 + 48 * j) = 2 := by
  exact ⟨(green_knot_iff _).mpr (by omega), (red_knot_iff _).mpr (by omega), by omega⟩

/-- The fixed difference of the sinus-to-crest comparison: if the green-to-red
    start is two above the red-to-green start, the ends stay two apart. -/
theorem fixed_difference_two {x y z w : Nat}
    (hx : RedToGreenPassage x z) (hy : GreenToRedPassage y w) :
    y = x + 2 ↔ w = z + 2 := by
  have h1 := red_to_green_passage_formula hx
  have h2 := green_to_red_passage_formula hy
  omega

theorem fixed_difference_unique {x y z w : Nat}
    (hx : RedToGreenPassage x z) (hy : GreenToRedPassage y w)
    (hsame : w + x = z + y) : y = x + 2 := by
  have h1 := red_to_green_passage_formula hx
  have h2 := green_to_red_passage_formula hy
  omega

theorem knot_examples :
    followRoute [RouteMove.shortShoot, RouteMove.longShoot, RouteMove.shortShoot] 47 = some 27 ∧
    followRoute [RouteMove.longShoot, RouteMove.shortShoot, RouteMove.longShoot] 49 = some 57 ∧
    GreenKnot 41 ∧ RedKnot 43 ∧ isVine 27 ∧ isVine 57 := by
  rw [green_knot_iff, red_knot_iff]
  unfold isVine
  decide

/-! ## Reversals of the doubled comparison -/

/-- Comparison of a near node `x` with a far node `y`, where the stretch between
    them has `used` doublings and the equal share is `share`.
    Positive when `2^share * y > 2^used * x`. -/
def DoublingPositive (share used x y : Nat) : Prop :=
  2 ^ used * x < 2 ^ share * y

def DoublingNegative (share used x y : Nat) : Prop :=
  2 ^ share * y < 2 ^ used * x

/-- The comparison identities between consecutive cuts. -/
theorem doubling_slide_identity {share used usedNext e f x y x' y' : Nat}
    (hx : 3 * x' + 1 = 2 ^ e * x)
    (hy : 3 * y' + 1 = 2 ^ f * y)
    (hu : usedNext + e = used + f) :
    2 ^ f * (2 ^ share * y) = 3 * (2 ^ share * y') + 2 ^ share ∧
    2 ^ f * (2 ^ used * x) = 3 * (2 ^ usedNext * x') + 2 ^ usedNext := by
  constructor
  · calc
      2 ^ f * (2 ^ share * y) = 2 ^ share * (2 ^ f * y) := by ac_rfl
      _ = 2 ^ share * (3 * y' + 1) := by rw [hy]
      _ = 3 * (2 ^ share * y') + 2 ^ share := by
        rw [Nat.mul_add, Nat.mul_one]
        ac_rfl
  · calc
      2 ^ f * (2 ^ used * x) = 2 ^ usedNext * (2 ^ e * x) := by
        rw [← Nat.mul_assoc, ← Nat.pow_add, ← Nat.mul_assoc, ← Nat.pow_add]
        congr 2
        omega
      _ = 2 ^ usedNext * (3 * x' + 1) := by rw [hx]
      _ = 3 * (2 ^ usedNext * x') + 2 ^ usedNext := by
        rw [Nat.mul_add, Nat.mul_one]
        ac_rfl

theorem same_shortfall_equal_nodes {share used x y : Nat}
    (hx : x % 2 = 1) (hy : y % 2 = 1)
    (heq : 2 ^ used * x = 2 ^ share * y) : used = share ∧ x = y := by
  by_cases h1 : used < share
  · obtain ⟨q, hq⟩ := two_pow_split_mod (show used + 1 ≤ share by omega)
    rw [hq] at heq
    have hpos : 0 < 2 ^ used := Nat.pow_pos (by decide)
    have : x = 2 * (q * y) := by
      apply Nat.eq_of_mul_eq_mul_left hpos
      rw [heq, Nat.pow_add]
      simp only [Nat.pow_one]
      ac_rfl
    omega
  · by_cases h2 : share < used
    · obtain ⟨q, hq⟩ := two_pow_split_mod (show share + 1 ≤ used by omega)
      rw [hq] at heq
      have hpos : 0 < 2 ^ share := Nat.pow_pos (by decide)
      have : y = 2 * (q * x) := by
        apply Nat.eq_of_mul_eq_mul_left hpos
        rw [← heq, Nat.pow_add]
        simp only [Nat.pow_one]
        ac_rfl
      omega
    · have hue : used = share := by omega
      subst hue
      exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) heq⟩

/-- **A reversal from positive to negative forces a shortfall of at least three.**
    At the new cut, `x' = 2^d * y' + t` with `t` positive and odd and
    `3 * t + 1 < 2^d`. -/
theorem reversal_forces_shortfall {share used usedNext e f x y x' y' : Nat}
    (hx : 3 * x' + 1 = 2 ^ e * x)
    (hy : 3 * y' + 1 = 2 ^ f * y)
    (hu : usedNext + e = used + f)
    (hxo : x' % 2 = 1)
    (hpos : DoublingPositive share used x y)
    (hneg : DoublingNegative share usedNext x' y') :
    ∃ d t, d + usedNext = share ∧ 3 ≤ d ∧ x' = 2 ^ d * y' + t ∧
      1 ≤ t ∧ t % 2 = 1 ∧ 3 * t + 1 < 2 ^ d := by
  obtain ⟨hA, hB⟩ := doubling_slide_identity (share := share) hx hy hu
  unfold DoublingPositive at hpos
  unfold DoublingNegative at hneg
  have hf : 0 < 2 ^ f := Nat.pow_pos (by decide)
  have hscaled := Nat.mul_lt_mul_of_pos_left hpos hf
  have hpowers : 2 ^ usedNext < 2 ^ share := by omega
  have hlt : usedNext < share := by
    by_cases h : usedNext < share
    · exact h
    · have := Nat.pow_le_pow_right (n := 2) (by decide) (show share ≤ usedNext by omega)
      omega
  let d := share - usedNext
  have hd : d + usedNext = share := by omega
  have hshare : 2 ^ share = 2 ^ usedNext * 2 ^ d := by
    rw [← Nat.pow_add, Nat.add_comm, hd]
  have hp : 0 < 2 ^ usedNext := Nat.pow_pos (by decide)
  have hnew : 2 ^ d * y' < x' := by
    have : 2 ^ usedNext * (2 ^ d * y') < 2 ^ usedNext * x' := by
      rw [← Nat.mul_assoc, ← hshare]
      exact hneg
    exact Nat.lt_of_mul_lt_mul_left this
  let t := x' - 2 ^ d * y'
  have ht : x' = 2 ^ d * y' + t := by omega
  have hrel : 2 ^ e * x + 2 ^ d = 2 ^ (d + f) * y + 3 * t + 1 := by
    -- 3*x' + 1 = 2^e*x and 3*y' + 1 = 2^f*y
    have h1 : 3 * x' = 2 ^ d * (3 * y') + 3 * t := by
      rw [ht, Nat.mul_add]
      ac_rfl
    have h2 : 2 ^ d * (3 * y') + 2 ^ d = 2 ^ (d + f) * y := by
      rw [Nat.pow_add, Nat.mul_assoc, ← hy, Nat.mul_add, Nat.mul_one]
    omega
  have hgap : 2 ^ e * x < 2 ^ (d + f) * y := by
    have hold := Nat.mul_lt_mul_of_pos_left hpos (Nat.pow_pos (n := e + 0) (by decide : 0 < 2))
    -- scale both sides by 2^used
    have h1 : 2 ^ used * (2 ^ e * x) < 2 ^ used * (2 ^ (d + f) * y) := by
      have hm := Nat.mul_lt_mul_of_pos_left hpos (Nat.pow_pos (n := e) (by decide : 0 < 2))
      have l : 2 ^ e * (2 ^ used * x) = 2 ^ used * (2 ^ e * x) := by ac_rfl
      have rr : 2 ^ e * (2 ^ share * y) = 2 ^ used * (2 ^ (d + f) * y) := by
        simp only [← Nat.mul_assoc, ← Nat.pow_add]
        congr 2
        omega
      rw [← l, ← rr]
      exact hm
    clear hold
    exact Nat.lt_of_mul_lt_mul_left h1
  have hbound : 3 * t + 1 < 2 ^ d := by omega
  have hd1 : 1 ≤ d := by omega
  have htodd : t % 2 = 1 := by
    obtain ⟨q, hq⟩ := two_pow_split_mod hd1
    have : 2 ^ d * y' = 2 * (q * y') := by
      rw [hq]
      simp only [Nat.pow_one]
      ac_rfl
    omega
  have ht1 : 1 ≤ t := by omega
  have hd3 : 3 ≤ d := by
    by_cases h : 3 ≤ d
    · exact h
    · have hd' : d = 1 ∨ d = 2 := by omega
      rcases hd' with h1 | h1
      · rw [h1] at hbound
        simp at hbound
        omega
      · rw [h1] at hbound
        simp at hbound
        omega
  exact ⟨d, t, hd, hd3, ht, ht1, htodd, hbound⟩

theorem reversal_offset_three {x y t : Nat}
    (hx : x % 3 ≠ 0) (hy : y % 3 ≠ 0)
    (hyo : y % 2 = 1)
    (he : x = 2 ^ 3 * y + t) (ht : 1 ≤ t) (ho : t % 2 = 1)
    (hb : 3 * t + 1 < 2 ^ 3) :
    GreenKnot x ∧ x % 48 = 41 ∧ y % 6 = 5 ∧ x % 3 = 2 ∧ y % 3 = 2 ∧
    x = 8 * y + 1 := by
  have ht1 : t = 1 := by simp at hb; omega
  subst ht1
  simp at he
  have hy6 : y % 6 = 5 := by
    have h6 := Nat.div_add_mod y 6
    have hlt : y % 6 < 6 := Nat.mod_lt _ (by decide)
    have hc : y % 6 = 0 ∨ y % 6 = 1 ∨ y % 6 = 2 ∨ y % 6 = 3 ∨ y % 6 = 4 ∨ y % 6 = 5 := by omega
    rcases hc with h | h | h | h | h | h <;> omega
  have h41 : x % 48 = 41 := by
    have h6 := Nat.div_add_mod y 6
    omega
  exact ⟨(green_knot_iff x).mpr h41, h41, by omega, by omega, by omega, by omega⟩

/-- Shortfall three: the two preceding combined steps are a short shoot and a
    long shoot, neither followed by a planting. -/
theorem shortfall_three_preceding_moves {x y a b e1 e2 : Nat}
    (h48 : x % 48 = 41) (hx : x = 8 * y + 1)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2)
    (ha : a % 2 = 1) (hb : b % 2 = 1)
    (h1 : 3 * b + 1 = 2 ^ e1 * a)
    (h2 : 3 * x + 1 = 2 ^ e2 * b) :
    e1 = 1 ∧ e2 = 2 ∧ b = 6 * y + 1 ∧ a = 9 * y + 2 := by
  have c2 := combined_predecessor_classification he2 hb h2
  have he2' : e2 = 2 := c2.2.1 (by omega)
  subst he2'
  simp at h2
  have hb6 : b = 6 * y + 1 := by omega
  have hb4 : b % 4 = 3 := by omega
  have c1 := combined_predecessor_classification he1 ha h1
  have he1' : e1 = 1 := c1.1 hb4
  subst he1'
  simp at h1
  exact ⟨rfl, rfl, hb6, by omega⟩

/-- **Shortfall four: the near node is a limb sprout.** The node immediately
    before it is a seed, reached through a planting. -/
theorem reversal_offset_four {x y t : Nat}
    (hx : x % 3 ≠ 0) (hy : y % 3 ≠ 0)
    (hyo : y % 2 = 1)
    (he : x = 2 ^ 4 * y + t) (ht : 1 ≤ t) (ho : t % 2 = 1)
    (hb : 3 * t + 1 < 2 ^ 4) :
    (x = 16 * y + 1 ∧ x % 3 = 2 ∧ y % 3 = 1 ∧ (12 * y + 1) % 8 = 5 ∧
      3 * x + 1 = 4 * (12 * y + 1)) ∨
    (x = 16 * y + 3 ∧ x % 3 = y % 3 ∧ (24 * y + 5) % 8 = 5 ∧
      3 * x + 1 = 2 * (24 * y + 5)) := by
  have ht' : t = 1 ∨ t = 3 := by simp at hb; omega
  simp at he
  rcases ht' with rfl | rfl
  · left
    omega
  · right
    omega

theorem shortfall_four_preceding_moves {x y a b t e1 e2 : Nat}
    (hx : x % 3 ≠ 0) (hy : y % 3 ≠ 0) (hyo : y % 2 = 1)
    (he : x = 2 ^ 4 * y + t) (ht : 1 ≤ t) (ho : t % 2 = 1)
    (hbd : 3 * t + 1 < 2 ^ 4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2)
    (ha : a % 2 = 1) (hb : b % 2 = 1)
    (h1 : 3 * b + 1 = 2 ^ e1 * a)
    (h2 : 3 * x + 1 = 2 ^ e2 * b) :
    3 ≤ e1 ∧ b % 8 = 5 ∧
      ((e2 = 2 ∧ x % 3 = 2 ∧ y % 3 = 1) ∨
       (e2 = 1 ∧ x % 3 = y % 3)) := by
  have h := reversal_offset_four hx hy hyo he ht ho hbd
  have c1 := combined_predecessor_classification he1 ha h1
  have c2 := combined_predecessor_classification he2 hb h2
  rcases h with ⟨hx1, hx3, hy3, hs, _⟩ | ⟨hx1, hxy, hs, _⟩
  · have e2v : e2 = 2 := c2.2.1 (by omega)
    subst e2v
    simp at h2
    have : b = 12 * y + 1 := by omega
    subst this
    exact ⟨c1.2.2 hs, hs, Or.inl ⟨rfl, hx3, hy3⟩⟩
  · have e2v : e2 = 1 := c2.1 (by omega)
    subst e2v
    simp at h2
    have : b = 24 * y + 5 := by omega
    subst this
    exact ⟨c1.2.2 hs, hs, Or.inr ⟨rfl, hxy⟩⟩

/-! ## Closed routes and the unavoidable reversal -/

/-- Cumulative doublings from the starting cut. -/
def cumulativeDoublings (e : Nat → Nat) (start : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => cumulativeDoublings e start n + e (start + n)

theorem cumulativeDoublings_add (e : Nat → Nat) (start a b : Nat) :
    cumulativeDoublings e start (a + b) =
      cumulativeDoublings e start a + cumulativeDoublings e (start + a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega]
    simp only [cumulativeDoublings]
    rw [ih]
    have : start + (a + b) = start + a + b := by omega
    rw [this]
    omega

theorem cumulativeDoublings_slide (e : Nat → Nat) (start n : Nat) :
    cumulativeDoublings e (start + 1) n + e start =
      cumulativeDoublings e start n + e (start + n) := by
  have h1 := cumulativeDoublings_add e start 1 n
  have h2 := cumulativeDoublings_add e start n 1
  have e1 : cumulativeDoublings e start 1 = e start := by
    simp [cumulativeDoublings]
  have e2 : cumulativeDoublings e (start + n) 1 = e (start + n) := by
    simp [cumulativeDoublings]
  rw [Nat.add_comm 1 n, h2, e1, e2] at h1
  omega

theorem cumulativeDoublings_period (e : Nat → Nat) (period : Nat)
    (hp : ∀ i, e (i + period) = e i) (start n : Nat) :
    cumulativeDoublings e (start + period) n = cumulativeDoublings e start n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [cumulativeDoublings]
    rw [ih]
    have : start + period + n = start + n + period := by omega
    rw [this, hp]

/-- A closed route read at the cuts immediately before shoots. -/
structure DoublingClosedRoute where
  shootCount : Nat
  node : Nat → Nat
  doublings : Nat → Nat
  doublings_pos : ∀ i, 1 ≤ doublings i
  node_odd : ∀ i, node i % 2 = 1
  node_not_vine : ∀ i, node i % 3 ≠ 0
  step : ∀ i, 3 * node (i + 1) + 1 = 2 ^ doublings i * node i
  node_period : ∀ i, node (i + shootCount) = node i
  doublings_period : ∀ i, doublings (i + shootCount) = doublings i

def routeUsed (R : DoublingClosedRoute) (width i : Nat) : Nat :=
  cumulativeDoublings R.doublings i width

theorem route_node_mul_period (R : DoublingClosedRoute) (i k : Nat) :
    R.node (i + k * R.shootCount) = R.node i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, R.node_period, ih]

theorem route_cumulative_mul_period (R : DoublingClosedRoute) (k : Nat) :
    cumulativeDoublings R.doublings 0 (k * R.shootCount) =
      k * cumulativeDoublings R.doublings 0 R.shootCount := by
  induction k with
  | zero => simp [cumulativeDoublings]
  | succ k ih =>
    rw [Nat.succ_mul, cumulativeDoublings_add, ih, Nat.zero_add, Nat.succ_mul]
    congr 1
    -- shift back to zero
    have general : ∀ q, cumulativeDoublings R.doublings (q * R.shootCount) R.shootCount =
        cumulativeDoublings R.doublings 0 R.shootCount := by
      intro q
      induction q with
      | zero => simp
      | succ q ihq =>
        rw [Nat.succ_mul, cumulativeDoublings_period R.doublings R.shootCount R.doublings_period]
        exact ihq
    exact general k

/-- Strict or weak products along a chain of windows advancing by `width`. -/
theorem window_chain_positive (R : DoublingClosedRoute) (width share start : Nat) :
    ∀ n,
      (∀ j, j < n → DoublingPositive share (routeUsed R width (start + j * width))
        (R.node (start + j * width)) (R.node (start + j * width + width))) →
      1 ≤ n →
      2 ^ cumulativeDoublings R.doublings start (n * width) * R.node start <
        2 ^ (share * n) * R.node (start + n * width) := by
  intro n
  induction n with
  | zero => intro _ h; omega
  | succ n ih =>
    intro h _
    have last := h n (by omega)
    unfold DoublingPositive routeUsed at last
    have split := cumulativeDoublings_add R.doublings start (n * width) width
    cases n with
    | zero =>
      simpa [cumulativeDoublings] using last
    | succ m =>
      have prev := ih (fun j hj => h j (by omega)) (by omega)
      -- multiply previous inequality by 2^(last window)
      let L := cumulativeDoublings R.doublings (start + (m + 1) * width) width
      have p1 := Nat.mul_lt_mul_of_pos_left prev (Nat.pow_pos (n := L) (by decide : 0 < 2))
      have p2 := Nat.mul_lt_mul_of_pos_left last
        (Nat.pow_pos (n := share * (m + 1)) (by decide : 0 < 2))
      have eL :
          2 ^ L * (2 ^ cumulativeDoublings R.doublings start ((m + 1) * width) * R.node start) =
          2 ^ cumulativeDoublings R.doublings start ((m + 1 + 1) * width) * R.node start := by
        rw [Nat.succ_mul (m + 1) width, split, Nat.pow_add]
        dsimp [L]
        ac_rfl
      have eM :
          2 ^ L * (2 ^ (share * (m + 1)) * R.node (start + (m + 1) * width)) =
          2 ^ (share * (m + 1)) *
            (2 ^ cumulativeDoublings R.doublings (start + (m + 1) * width) width *
              R.node (start + (m + 1) * width)) := by
        dsimp [L]
        ac_rfl
      have eR :
          2 ^ (share * (m + 1)) *
            (2 ^ share * R.node (start + (m + 1) * width + width)) =
          2 ^ (share * (m + 1 + 1)) * R.node (start + (m + 1 + 1) * width) := by
        rw [Nat.mul_succ share (m + 1), Nat.pow_add, Nat.succ_mul (m + 1) width,
          Nat.add_assoc start]
        ac_rfl
      rw [eL, eM] at p1
      rw [eR] at p2
      exact Nat.lt_trans p1 p2

theorem window_chain_negative (R : DoublingClosedRoute) (width share start : Nat) :
    ∀ n,
      (∀ j, j < n → DoublingNegative share (routeUsed R width (start + j * width))
        (R.node (start + j * width)) (R.node (start + j * width + width))) →
      1 ≤ n →
      2 ^ (share * n) * R.node (start + n * width) <
        2 ^ cumulativeDoublings R.doublings start (n * width) * R.node start := by
  intro n
  induction n with
  | zero => intro _ h; omega
  | succ n ih =>
    intro h _
    have last := h n (by omega)
    unfold DoublingNegative routeUsed at last
    have split := cumulativeDoublings_add R.doublings start (n * width) width
    cases n with
    | zero =>
      simpa [cumulativeDoublings] using last
    | succ m =>
      have prev := ih (fun j hj => h j (by omega)) (by omega)
      let L := cumulativeDoublings R.doublings (start + (m + 1) * width) width
      have p1 := Nat.mul_lt_mul_of_pos_left prev (Nat.pow_pos (n := L) (by decide : 0 < 2))
      have p2 := Nat.mul_lt_mul_of_pos_left last
        (Nat.pow_pos (n := share * (m + 1)) (by decide : 0 < 2))
      have eL :
          2 ^ L * (2 ^ cumulativeDoublings R.doublings start ((m + 1) * width) * R.node start) =
          2 ^ cumulativeDoublings R.doublings start ((m + 1 + 1) * width) * R.node start := by
        rw [Nat.succ_mul (m + 1) width, split, Nat.pow_add]
        dsimp [L]
        ac_rfl
      have eM :
          2 ^ L * (2 ^ (share * (m + 1)) * R.node (start + (m + 1) * width)) =
          2 ^ (share * (m + 1)) *
            (2 ^ cumulativeDoublings R.doublings (start + (m + 1) * width) width *
              R.node (start + (m + 1) * width)) := by
        dsimp [L]
        ac_rfl
      have eR :
          2 ^ (share * (m + 1)) *
            (2 ^ share * R.node (start + (m + 1) * width + width)) =
          2 ^ (share * (m + 1 + 1)) * R.node (start + (m + 1 + 1) * width) := by
        rw [Nat.mul_succ share (m + 1), Nat.pow_add, Nat.succ_mul (m + 1) width,
          Nat.add_assoc start]
        ac_rfl
      rw [eL, eM] at p1
      rw [eR] at p2
      exact Nat.lt_trans p2 p1

def CutPositive (R : DoublingClosedRoute) (width share i : Nat) : Prop :=
  DoublingPositive share (routeUsed R width i) (R.node i) (R.node (i + width))

def CutNegative (R : DoublingClosedRoute) (width share i : Nat) : Prop :=
  DoublingNegative share (routeUsed R width i) (R.node i) (R.node (i + width))

/-- The equal-share condition over one whole lap. -/
def EqualShare (R : DoublingClosedRoute) (width share : Nat) : Prop :=
  share * R.shootCount = width * cumulativeDoublings R.doublings 0 R.shootCount

theorem cumulative_shift_mul_period (R : DoublingClosedRoute) (start k : Nat) :
    cumulativeDoublings R.doublings start (k * R.shootCount) =
      k * cumulativeDoublings R.doublings 0 R.shootCount := by
  have h1 := cumulativeDoublings_add R.doublings 0 start (k * R.shootCount)
  have h2 := cumulativeDoublings_add R.doublings 0 (k * R.shootCount) start
  rw [Nat.zero_add] at h1
  rw [Nat.zero_add] at h2
  have perm : ∀ q n, cumulativeDoublings R.doublings (q * R.shootCount) n =
      cumulativeDoublings R.doublings 0 n := by
    intro q n
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, cumulativeDoublings_period R.doublings R.shootCount R.doublings_period]
      exact ih
  rw [Nat.add_comm start (k * R.shootCount), h2, perm] at h1
  rw [← route_cumulative_mul_period R k]
  omega

theorem closed_window_balance (R : DoublingClosedRoute) (width share start : Nat)
    (hs : EqualShare R width share) :
    cumulativeDoublings R.doublings start (R.shootCount * width) = share * R.shootCount := by
  rw [Nat.mul_comm R.shootCount width, cumulative_shift_mul_period]
  exact hs.symm

theorem route_shootCount_pos (R : DoublingClosedRoute) (width : Nat)
    (hw0 : 1 ≤ width) (hw : width < R.shootCount) : 1 ≤ R.shootCount := by omega

/-- No cut of a primitive closed route has equal doubling comparison. -/
theorem closed_route_comparison_never_equal (R : DoublingClosedRoute) (width share : Nat)
    (hprim : ∀ i j, i ≤ j → j < i + R.shootCount → R.node i = R.node j → i = j)
    (hw0 : 1 ≤ width) (hw : width < R.shootCount) (i : Nat) :
    CutPositive R width share i ∨ CutNegative R width share i := by
  unfold CutPositive CutNegative DoublingPositive DoublingNegative
  by_cases h1 : 2 ^ routeUsed R width i * R.node i < 2 ^ share * R.node (i + width)
  · exact Or.inl h1
  · by_cases h2 : 2 ^ share * R.node (i + width) < 2 ^ routeUsed R width i * R.node i
    · exact Or.inr h2
    · have heq : 2 ^ routeUsed R width i * R.node i = 2 ^ share * R.node (i + width) := by omega
      have := same_shortfall_equal_nodes (R.node_odd i) (R.node_odd (i + width)) heq
      have := hprim i (i + width) (by omega) (by omega) this.2
      omega

theorem closed_route_both_signs (R : DoublingClosedRoute) (width share : Nat)
    (hs : EqualShare R width share)
    (hprim : ∀ i j, i ≤ j → j < i + R.shootCount → R.node i = R.node j → i = j)
    (hw0 : 1 ≤ width) (hw : width < R.shootCount) :
    (∃ i, CutPositive R width share i) ∧ (∃ i, CutNegative R width share i) := by
  have hN : 1 ≤ R.shootCount := by omega
  have hbal := closed_window_balance R width share 0 hs
  have hnode : R.node (0 + R.shootCount * width) = R.node 0 := by
    rw [Nat.mul_comm R.shootCount width]
    exact route_node_mul_period R 0 width
  constructor
  · by_cases hp : ∃ i, CutPositive R width share i
    · exact hp
    · exfalso
      have hall : ∀ j, j < R.shootCount →
          DoublingNegative share (routeUsed R width (0 + j * width))
            (R.node (0 + j * width)) (R.node (0 + j * width + width)) := by
        intro j _
        rcases closed_route_comparison_never_equal R width share hprim hw0 hw (0 + j * width) with h | h
        · exact absurd ⟨_, h⟩ hp
        · exact h
      have := window_chain_negative R width share 0 R.shootCount hall hN
      rw [hbal, hnode] at this
      exact Nat.lt_irrefl _ this
  · by_cases hp : ∃ i, CutNegative R width share i
    · exact hp
    · exfalso
      have hall : ∀ j, j < R.shootCount →
          DoublingPositive share (routeUsed R width (0 + j * width))
            (R.node (0 + j * width)) (R.node (0 + j * width + width)) := by
        intro j _
        rcases closed_route_comparison_never_equal R width share hprim hw0 hw (0 + j * width) with h | h
        · exact h
        · exact absurd ⟨_, h⟩ hp
      have := window_chain_positive R width share 0 R.shootCount hall hN
      rw [hbal, hnode] at this
      exact Nat.lt_irrefl _ this

theorem cutPositive_period (R : DoublingClosedRoute) (width share i k : Nat) :
    CutPositive R width share (i + k * R.shootCount) ↔ CutPositive R width share i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step : ∀ j, CutPositive R width share (j + R.shootCount) ↔ CutPositive R width share j := by
      intro j
      unfold CutPositive routeUsed
      rw [cumulativeDoublings_period R.doublings R.shootCount R.doublings_period, R.node_period]
      have : j + R.shootCount + width = j + width + R.shootCount := by omega
      rw [this, R.node_period]
    rw [Nat.succ_mul, ← Nat.add_assoc, step, ih]

theorem cutNegative_period (R : DoublingClosedRoute) (width share i k : Nat) :
    CutNegative R width share (i + k * R.shootCount) ↔ CutNegative R width share i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step : ∀ j, CutNegative R width share (j + R.shootCount) ↔ CutNegative R width share j := by
      intro j
      unfold CutNegative routeUsed
      rw [cumulativeDoublings_period R.doublings R.shootCount R.doublings_period, R.node_period]
      have : j + R.shootCount + width = j + width + R.shootCount := by omega
      rw [this, R.node_period]
    rw [Nat.succ_mul, ← Nat.add_assoc, step, ih]

/-- Somewhere around a primitive closed route, a positive comparison is followed
    immediately by a negative comparison. -/
theorem closed_route_exists_reversal (R : DoublingClosedRoute) (width share : Nat)
    (hs : EqualShare R width share)
    (hprim : ∀ i j, i ≤ j → j < i + R.shootCount → R.node i = R.node j → i = j)
    (hw0 : 1 ≤ width) (hw : width < R.shootCount) :
    ∃ i, CutPositive R width share i ∧ CutNegative R width share (i + 1) := by
  obtain ⟨⟨p, hp⟩, ⟨n, hn⟩⟩ := closed_route_both_signs R width share hs hprim hw0 hw
  let n' := n + p * R.shootCount
  have hn0 : n ≤ n' := Nat.le_add_right _ _
  have hpN : p ≤ n' := by
    have : p ≤ p * R.shootCount := Nat.le_mul_of_pos_right p (by omega)
    dsimp [n']
    omega
  have hneg : CutNegative R width share n' :=
    (cutNegative_period R width share n p).mpr hn
  have hone : (n' - p) ≤ (n' - p) * R.shootCount :=
    Nat.le_mul_of_pos_right _ (by omega)
  let p' := p + (n' - p) * R.shootCount
  -- Find a negative cut after p, starting from p.
  have hpn : p ≤ n' := hpN
  have hsearch : ∀ d, CutNegative R width share (p + d) →
      ∃ i, CutPositive R width share i ∧ CutNegative R width share (i + 1) ∨
        CutNegative R width share p := by
    intro d
    induction d with
    | zero =>
      intro h
      exact ⟨0, Or.inr (by simpa using h)⟩
    | succ d ih =>
      intro h
      rcases closed_route_comparison_never_equal R width share hprim hw0 hw (p + d) with hprev | hprev
      · exact ⟨p + d, Or.inl ⟨hprev, by simpa [Nat.add_assoc] using h⟩⟩
      · exact ih hprev
  have hres := hsearch (n' - p) (by
    rw [show p + (n' - p) = n' by omega]
    exact hneg)
  obtain ⟨i, hi | hi⟩ := hres
  · exact ⟨i, hi⟩
  · rcases closed_route_comparison_never_equal R width share hprim hw0 hw p with h | h
    · -- positive and negative cannot hold together
      unfold CutPositive DoublingPositive at h
      unfold CutNegative DoublingNegative at hi
      omega
    · unfold CutPositive DoublingPositive at hp
      unfold CutNegative DoublingNegative at h
      omega

/-- A cut where a reversal can land satisfies this necessary condition. -/
def ReversalCondition (R : DoublingClosedRoute) (width share i : Nat) : Prop :=
  ∃ d t, d + routeUsed R width i = share ∧ 3 ≤ d ∧
    R.node i = 2 ^ d * R.node (i + width) + t ∧
    1 ≤ t ∧ t % 2 = 1 ∧ 3 * t + 1 < 2 ^ d

/-- **Every primitive closed route has a cut satisfying the reversal condition,
    for every proper width with a whole-number equal share.** -/
theorem closed_route_has_reversal_condition (R : DoublingClosedRoute) (width share : Nat)
    (hs : EqualShare R width share)
    (hprim : ∀ i j, i ≤ j → j < i + R.shootCount → R.node i = R.node j → i = j)
    (hw0 : 1 ≤ width) (hw : width < R.shootCount) :
    ∃ i, ReversalCondition R width share i := by
  obtain ⟨i, hp, hn⟩ := closed_route_exists_reversal R width share hs hprim hw0 hw
  refine ⟨i + 1, ?_⟩
  have hu : routeUsed R width (i + 1) + R.doublings i =
      routeUsed R width i + R.doublings (i + width) :=
    cumulativeDoublings_slide R.doublings i width
  unfold CutPositive at hp
  unfold CutNegative at hn
  have hy := R.step (i + width)
  have e : i + 1 + width = i + width + 1 := by omega
  rw [e] at hn
  unfold ReversalCondition
  rw [e]
  exact reversal_forces_shortfall (R.step i) hy hu (R.node_odd (i + 1)) hp hn

theorem two_pow_mod_three_even (k : Nat) : 2 ^ (2 * k) % 3 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.pow_add, Nat.mul_mod, ih]

/-- The parity of the doublings records the outgoing shoot colour. -/
theorem route_outgoing_colour (R : DoublingClosedRoute) (i : Nat) :
    (R.doublings i % 2 = 1 ∧ R.node i % 3 = 2) ∨
    (R.doublings i % 2 = 0 ∧ R.node i % 3 = 1) := by
  have h := R.step i
  have hv := R.node_not_vine i
  have hd := Nat.div_add_mod (R.doublings i) 2
  by_cases he : R.doublings i % 2 = 0
  · right
    refine ⟨he, ?_⟩
    have hp : 2 ^ R.doublings i % 3 = 1 := by
      rw [show R.doublings i = 2 * (R.doublings i / 2) by omega]
      exact two_pow_mod_three_even _
    have hm := congrArg (fun z => z % 3) h
    rw [Nat.mul_mod, hp] at hm
    omega
  · left
    have ho : R.doublings i % 2 = 1 := by omega
    refine ⟨ho, ?_⟩
    have hp : 2 ^ R.doublings i % 3 = 2 := by
      rw [show R.doublings i = 2 * (R.doublings i / 2) + 1 by omega, Nat.pow_succ,
        Nat.mul_mod, two_pow_mod_three_even]
    have hm := congrArg (fun z => z % 3) h
    rw [Nat.mul_mod, hp] at hm
    have hlt : R.node i % 3 < 3 := Nat.mod_lt _ (by decide)
    omega

theorem routeUsed_period (R : DoublingClosedRoute) (width i k : Nat) :
    routeUsed R width (i + k * R.shootCount) = routeUsed R width i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    unfold routeUsed at *
    rw [cumulativeDoublings_period R.doublings R.shootCount R.doublings_period]
    exact ih

/-- The structural test at a cut, using only the recorded doublings.
    Shortfall 0, 1 and 2 are impossible; 3 requires a green knot; 4 requires a
    limb sprout; 5 or more is left open. The cut is given as `a + 2`. -/
def CutStructurallyPossible (R : DoublingClosedRoute) (width share a : Nat) : Prop :=
  (share = routeUsed R width (a + 2) + 3 ∧
    R.doublings a = 1 ∧ R.doublings (a + 1) = 2 ∧
    R.doublings (a + 2) % 2 = 1 ∧ R.doublings (a + 2 + width) % 2 = 1) ∨
  (share = routeUsed R width (a + 2) + 4 ∧
    3 ≤ R.doublings a ∧
    ((R.doublings (a + 1) = 2 ∧ R.doublings (a + 2) % 2 = 1 ∧
        R.doublings (a + 2 + width) % 2 = 0) ∨
     (R.doublings (a + 1) = 1 ∧
        R.doublings (a + 2) % 2 = R.doublings (a + 2 + width) % 2))) ∨
  (routeUsed R width (a + 2) + 5 ≤ share)

theorem reversal_condition_structural (R : DoublingClosedRoute) (width share a : Nat)
    (h : ReversalCondition R width share (a + 2)) :
    CutStructurallyPossible R width share a := by
  obtain ⟨d, t, hd, hd3, hx, ht, ho, hb⟩ := h
  have h1 := R.step a
  have h2 := R.step (a + 1)
  have colours := route_outgoing_colour R (a + 2)
  have coloursFar := route_outgoing_colour R (a + 2 + width)
  by_cases d3 : d = 3
  · subst d3
    have k := reversal_offset_three (R.node_not_vine (a + 2)) (R.node_not_vine (a + 2 + width))
      (R.node_odd _) hx ht ho hb
    obtain ⟨_, h48, _, hx3, hy3, hx8⟩ := k
    have prev := shortfall_three_preceding_moves h48 hx8
      (R.doublings_pos a) (R.doublings_pos (a + 1))
      (R.node_odd a) (R.node_odd (a + 1)) h1 h2
    exact Or.inl ⟨by omega, prev.1, prev.2.1, by omega, by omega⟩
  · by_cases d4 : d = 4
    · subst d4
      have prev := shortfall_four_preceding_moves
        (R.node_not_vine (a + 2)) (R.node_not_vine (a + 2 + width)) (R.node_odd _)
        hx ht ho hb (R.doublings_pos a) (R.doublings_pos (a + 1))
        (R.node_odd a) (R.node_odd (a + 1)) h1 h2
      refine Or.inr (Or.inl ⟨by omega, prev.1, ?_⟩)
      rcases prev.2.2 with ⟨e, hx3, hy3⟩ | ⟨e, hxy⟩
      · exact Or.inl ⟨e, by omega, by omega⟩
      · exact Or.inr ⟨e, by omega⟩
    · exact Or.inr (Or.inr (by omega))

/-- **The structural test.** If no cut passes the structural test, the primitive
    closed route is impossible. -/
theorem closed_route_exists_structurally_possible_cut
    (R : DoublingClosedRoute) (width share : Nat)
    (hs : EqualShare R width share)
    (hprim : ∀ i j, i ≤ j → j < i + R.shootCount → R.node i = R.node j → i = j)
    (hw0 : 1 ≤ width) (hw : width < R.shootCount) :
    ∃ a, CutStructurallyPossible R width share a := by
  obtain ⟨i, hi⟩ := closed_route_has_reversal_condition R width share hs hprim hw0 hw
  -- translate forward by two laps so that two preceding cuts are available
  let j := i + 2 * R.shootCount
  have hj : 2 ≤ j := by dsimp [j]; omega
  have hja : j - 2 + 2 = j := by omega
  refine ⟨j - 2, reversal_condition_structural R width share (j - 2) ?_⟩
  rw [hja]
  obtain ⟨d, t, hd, rest⟩ := hi
  refine ⟨d, t, ?_, rest.1, ?_, rest.2.2⟩
  · dsimp [j]
    rw [routeUsed_period]
    exact hd
  · dsimp [j]
    have e : i + 2 * R.shootCount + width = i + width + 2 * R.shootCount := by omega
    rw [e, route_node_mul_period, route_node_mul_period]
    exact rest.2.1

/-! ## The worked route: vine-tip plantings between `G₂R₂` and `G₂R₆` -/

def workedDoublingsList : List Nat := [2, 2, 1, 3, 2, 2, 1, 1, 1, 1, 1, 3]

def workedDoublings (i : Nat) : Nat := workedDoublingsList[i % 12]?.getD 0

theorem vine_example_nodes :
    followRoute
      [RouteMove.longShoot, RouteMove.longShoot, RouteMove.shortShoot, RouteMove.shortShoot,
       RouteMove.planting, RouteMove.longShoot, RouteMove.longShoot,
       RouteMove.shortShoot, RouteMove.shortShoot, RouteMove.shortShoot, RouteMove.shortShoot,
       RouteMove.shortShoot, RouteMove.shortShoot, RouteMove.planting] 683245 = some 1348093 ∧
    sprout 539847 = 2159389 ∧ sprout 337023 = 1348093 ∧
    longShoot 2159389 = some 2879185 ∧
    isVine 539847 ∧ isVine 337023 ∧ isVine 1065159 ∧
    901 + 1944 * 351 = 683245 ∧ 112357 + 157464 * 13 = 2159389 ∧
    901 + 1944 * 693 = 1348093 := by
  unfold isVine
  decide

theorem vine_example_full_limbs :
    followRoute [RouteMove.longShoot, RouteMove.longShoot, RouteMove.shortShoot,
      RouteMove.shortShoot] 683245 = some 539847 ∧
    followRoute [RouteMove.longShoot, RouteMove.longShoot, RouteMove.shortShoot,
      RouteMove.shortShoot, RouteMove.shortShoot, RouteMove.shortShoot,
      RouteMove.shortShoot, RouteMove.shortShoot] 2159389 = some 337023 ∧
    followRoute [RouteMove.longShoot, RouteMove.longShoot, RouteMove.shortShoot,
      RouteMove.shortShoot] 1348093 = some 1065159 := by
  decide

theorem cumulativeDoublings_congr {e f : Nat → Nat} (h : ∀ i, e i = f i) (start n : Nat) :
    cumulativeDoublings e start n = cumulativeDoublings f start n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [cumulativeDoublings, ih, h]

theorem workedDoublings_mod (i : Nat) : workedDoublings i = workedDoublings (i % 12) := by
  simp [workedDoublings]

theorem workedDoublings_add (i k : Nat) :
    workedDoublings (i + k) = workedDoublings (i % 12 + k) := by
  unfold workedDoublings
  have : (i + k) % 12 = (i % 12 + k) % 12 := by omega
  rw [this]

/-- **Every planting-at-vine route between `G₂R₂` and `G₂R₆` is excluded**,
    for any row numbers. -/
theorem vine_example_no_primitive_closed_route (R : DoublingClosedRoute)
    (hcount : R.shootCount = 12)
    (hd : ∀ i, R.doublings i = workedDoublings i)
    (hprim : ∀ i j, i ≤ j → j < i + R.shootCount → R.node i = R.node j → i = j) :
    False := by
  have hs : EqualShare R 6 10 := by
    unfold EqualShare
    rw [hcount, cumulativeDoublings_congr hd]
    decide
  obtain ⟨a, ha⟩ := closed_route_exists_structurally_possible_cut R 6 10 hs hprim
    (by decide) (by omega)
  unfold CutStructurallyPossible routeUsed at ha
  rw [cumulativeDoublings_congr hd] at ha
  simp only [hd] at ha
  let r := a % 12
  have hr : r < 12 := Nat.mod_lt _ (by decide)
  have shift : ∀ k, workedDoublings (a + k) = workedDoublings (r + k) :=
    fun k => workedDoublings_add a k
  have hcum : ∀ k, cumulativeDoublings workedDoublings (a + 2) k =
      cumulativeDoublings workedDoublings (r + 2) k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [cumulativeDoublings, ih]
      rw [Nat.add_assoc, Nat.add_assoc, shift]
  rw [hcum] at ha
  have ha0 : workedDoublings a = workedDoublings r := workedDoublings_mod a
  rw [ha0, shift 1, shift 2, show a + 2 + 6 = a + 8 by omega, shift 8,
    show r + 8 = r + 2 + 6 by omega] at ha
  have finite : ∀ q, q < 12 →
      ¬ ((10 = cumulativeDoublings workedDoublings (q + 2) 6 + 3 ∧
          workedDoublings q = 1 ∧ workedDoublings (q + 1) = 2 ∧
          workedDoublings (q + 2) % 2 = 1 ∧ workedDoublings (q + 2 + 6) % 2 = 1) ∨
        (10 = cumulativeDoublings workedDoublings (q + 2) 6 + 4 ∧
          3 ≤ workedDoublings q ∧
          ((workedDoublings (q + 1) = 2 ∧ workedDoublings (q + 2) % 2 = 1 ∧
              workedDoublings (q + 2 + 6) % 2 = 0) ∨
           (workedDoublings (q + 1) = 1 ∧
              workedDoublings (q + 2) % 2 = workedDoublings (q + 2 + 6) % 2))) ∨
        (cumulativeDoublings workedDoublings (q + 2) 6 + 5 ≤ 10)) := by
    decide
  exact finite r hr ha

theorem vine_example_sprout_not_green_knot : ¬ GreenKnot 2879185 := by
  rw [green_knot_iff]
  decide

/-! ## Rearranged colours in corresponding groups -/

/-- Number of long shoots in a colour list; `true` is a long shoot. -/
def greenCount : List Bool → Nat
  | [] => 0
  | true :: rest => greenCount rest + 1
  | false :: rest => greenCount rest

theorem greenCount_le_length (l : List Bool) : greenCount l ≤ l.length := by
  induction l with
  | nil => simp [greenCount]
  | cons c rest ih => cases c <;> simp [greenCount] <;> omega

theorem greenCount_append (l m : List Bool) :
    greenCount (l ++ m) = greenCount l + greenCount m := by
  induction l with
  | nil => simp [greenCount]
  | cons c rest ih => cases c <;> simp [greenCount, ih] <;> omega

/-- Splitting a cut between corresponding groups of at most five shoots.
    The near prefix and the far suffix are the parts that determine how far the
    green count of the window differs from the equal share. -/
structure RearrangedCut (R : DoublingClosedRoute) (width share a : Nat) where
  nearPrefix : List Bool
  nearSuffix : List Bool
  farPrefix : List Bool
  farSuffix : List Bool
  plantings : Nat
  prefix_lengths : nearPrefix.length = farPrefix.length
  suffix_lengths : nearSuffix.length = farSuffix.length
  group_small : nearPrefix.length + nearSuffix.length ≤ 5
  matching_greens : greenCount nearPrefix + greenCount nearSuffix =
    greenCount farPrefix + greenCount farSuffix
  shortfall_formula : share + greenCount farPrefix + 2 * plantings =
    routeUsed R width (a + 2) + greenCount nearPrefix + 1
  preceding_prefix : R.doublings a = 1 → R.doublings (a + 1) = 2 →
    2 ≤ nearPrefix.length → ∃ before, nearPrefix = before ++ [false, true]
  far_first : R.doublings (a + 2 + width) % 2 = 1 →
    ∃ after, farSuffix = false :: after

/-- A cut inside corresponding groups of at most five shoots can never pass
    the structural test. -/
theorem rearranged_cut_not_possible (R : DoublingClosedRoute) (width share a : Nat)
    (c : RearrangedCut R width share a) :
    ¬ CutStructurallyPossible R width share a := by
  intro h
  have hsf := c.shortfall_formula
  have hmatch := c.matching_greens
  have hpl := c.prefix_lengths
  have hsl := c.suffix_lengths
  have hsmall := c.group_small
  have l1 := greenCount_le_length c.nearPrefix
  have l2 := greenCount_le_length c.farSuffix
  -- the surplus is at most two
  have hsur1 : greenCount c.nearPrefix ≤ greenCount c.farPrefix + c.nearPrefix.length := by omega
  have hsur : greenCount c.nearPrefix ≤ greenCount c.farPrefix + 2 := by omega
  -- if the surplus reaches two ...
  rcases h with ⟨h3, ha, ha1, hred, hfar⟩ | ⟨h4, _, _⟩ | h5
  · -- shortfall three: no plantings and surplus exactly two
    have hsur2 : greenCount c.nearPrefix = greenCount c.farPrefix + 2 := by omega
    have hp2 : 2 ≤ c.nearPrefix.length := by omega
    obtain ⟨before, hbefore⟩ := c.preceding_prefix ha ha1 hp2
    obtain ⟨after, hafter⟩ := c.far_first hfar
    have hlenBefore : c.nearPrefix.length = before.length + 2 := by
      rw [hbefore, List.length_append]
      rfl
    have hgreenBefore : greenCount c.nearPrefix = greenCount before + 1 := by
      rw [hbefore, greenCount_append]
      simp [greenCount]
    have hlb := greenCount_le_length before
    have hprepend : 3 ≤ c.nearPrefix.length := by omega
    have hfarlen : c.farSuffix.length = after.length + 1 := by rw [hafter]; rfl
    have hfargreen : greenCount c.farSuffix = greenCount after := by rw [hafter]; rfl
    have hla := greenCount_le_length after
    omega
  · omega
  · omega

/-- **Rearranged corresponding groups: no primitive closed route.**
    This covers a self-graft split into two halves, and more generally twice as
    many equal sections as plantings. -/
theorem rearranged_groups_no_primitive_closed_route
    (R : DoublingClosedRoute) (width share : Nat)
    (hs : EqualShare R width share)
    (hprim : ∀ i j, i ≤ j → j < i + R.shootCount → R.node i = R.node j → i = j)
    (hw0 : 1 ≤ width) (hw : width < R.shootCount)
    (hgroups : ∀ a, Nonempty (RearrangedCut R width share a)) : False := by
  obtain ⟨a, ha⟩ := closed_route_exists_structurally_possible_cut R width share hs hprim hw0 hw
  obtain ⟨c⟩ := hgroups a
  exact rearranged_cut_not_possible R width share a c ha

/-! ## Common beginnings and different final red runs -/

/-- Three successive long shoots lead to a node congruent to 1 modulo 64. -/
theorem three_long_shoots_from_seed {seed a b x : Nat}
    (h1 : 3 * a + 1 = 4 * seed)
    (h2 : 3 * b + 1 = 4 * a)
    (h3 : 3 * x + 1 = 4 * b) : x % 64 = 1 := by
  have hseed1 : 1 ≤ seed := by omega
  have hx : 1 ≤ x := by omega
  have heq : 27 * x + 37 = 64 * seed := by omega
  have heq' : 27 * (x - 1) = 64 * (seed - 1) := by
    rw [Nat.mul_sub, Nat.mul_sub]
    simp only [Nat.mul_one]
    omega
  -- 19 * 27 = 513 = 8 * 64 + 1
  have hbez : (x - 1) + 64 * (8 * (x - 1)) = 64 * (19 * (seed - 1)) := by
    calc
      (x - 1) + 64 * (8 * (x - 1)) = 19 * (27 * (x - 1)) := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc]
        omega
      _ = 19 * (64 * (seed - 1)) := by rw [heq']
      _ = 64 * (19 * (seed - 1)) := by ac_rfl
  have hmod := congrArg (fun z => z % 64) hbez
  simp only [Nat.add_mul_mod_self_left, Nat.mul_mod_right] at hmod
  omega

theorem shortfall_five_not_one_mod_sixtyfour {x y t : Nat}
    (hx : x % 64 = 1) (hy : y % 2 = 1)
    (he : x = 2 ^ 5 * y + t) (ht : 1 ≤ t) (ho : t % 2 = 1)
    (hb : 3 * t + 1 < 2 ^ 5) : False := by
  have hposs : t = 1 ∨ t = 3 ∨ t = 5 ∨ t = 7 ∨ t = 9 := by
    simp at hb
    omega
  simp at he
  have hy2 := Nat.div_add_mod y 2
  rcases hposs with rfl | rfl | rfl | rfl | rfl <;> omega

/-- The cases that arise for a window of average limb length when all limbs have
    a common beginning and plant at their vines after different red tails. -/
def TerminalTailCut (R : DoublingClosedRoute) (width share a : Nat) : Prop :=
  -- two or more plantings, or one planting from a limb no longer than average
  share ≤ routeUsed R width (a + 2) ∨
  -- one planting from a longer limb
  (∃ interval : List Bool,
    interval.length ≤ 4 ∧
    share = routeUsed R width (a + 2) + greenCount interval ∧
    (3 ≤ R.doublings a →
      (R.doublings (a + 1) = 1 ∨ R.doublings (a + 1) = 2) →
      greenCount interval < 4) ∧
    (R.doublings a = 1 → R.doublings (a + 1) = 2 →
      2 ≤ interval.length → ∃ before, interval = before ++ [false, true]) ∧
    (R.doublings (a + 2 + width) % 2 = 1 →
      interval ≠ [] → ∃ after, interval = false :: after)) ∨
  -- no planting
  (∃ position : List Bool,
    position.length ≤ 3 ∧
    (position = [] ∨ ∃ rest, position = true :: rest) ∧
    share = routeUsed R width (a + 2) + 2 + greenCount position ∧
    (greenCount position = 1 → R.doublings a = 1 → R.doublings (a + 1) = 2 → False) ∧
    (greenCount position = 2 → 3 ≤ R.doublings a →
      (R.doublings (a + 1) = 1 ∨ R.doublings (a + 1) = 2) → False) ∧
    (greenCount position = 3 → R.node (a + 2) % 64 = 1))

theorem greenCount_pos_of_length {l : List Bool} :
    greenCount l = 0 ∨ 1 ≤ greenCount l := by omega

theorem terminal_tail_cut_no_reversal (R : DoublingClosedRoute) (width share a : Nat)
    (hc : TerminalTailCut R width share a) :
    ¬ ReversalCondition R width share (a + 2) := by
  intro hr
  have hstruct := reversal_condition_structural R width share a hr
  obtain ⟨d, t, hd, hd3, hx, ht, ho, hb⟩ := hr
  rcases hc with hnone | hcross | hinside
  · omega
  · obtain ⟨interval, hlen, hshort, hsprout, hending, hstart⟩ := hcross
    rcases hstruct with ⟨h3, ha, ha1, hred, hfar⟩ | ⟨h4, ha, hcases⟩ | h5
    · have hg := greenCount_le_length interval
      have hil : 2 ≤ interval.length := by omega
      have hine : interval ≠ [] := by
        intro hnil
        rw [hnil] at hil
        simp at hil
      obtain ⟨before, hbefore⟩ := hending ha ha1 hil
      obtain ⟨after, hafter⟩ := hstart hfar hine
      -- count: first element short, last two short-long, and all greens together
      have htotal : greenCount interval = 3 := by omega
      have hcountEnd : greenCount interval = greenCount before + 1 := by
        rw [hbefore, greenCount_append]
        simp [greenCount]
      have hlenEnd : interval.length = before.length + 2 := by
        rw [hbefore, List.length_append]
        rfl
      -- remove the first short shoot from `before`; `before` is nonempty
      cases before with
      | nil =>
        have := hlenEnd
        simp at hcountEnd hlenEnd
        omega
      | cons c rest =>
        have hc0 : c = false := by
          have hh := hbefore.symm.trans hafter
          simp only [List.cons_append, List.cons.injEq] at hh
          exact hh.1
        subst hc0
        have hcount : greenCount (false :: rest) = greenCount rest := rfl
        have := greenCount_le_length rest
        simp only [List.length_cons] at hlenEnd
        omega
    · have h4g : greenCount interval = 4 := by omega
      have hpair : R.doublings (a + 1) = 1 ∨ R.doublings (a + 1) = 2 := by
        rcases hcases with ⟨h, _, _⟩ | ⟨h, _⟩
        · exact Or.inr h
        · exact Or.inl h
      have := hsprout ha hpair
      omega
    · have hg := greenCount_le_length interval
      -- five or more missing doublings cannot fit in four positions
      omega
  · obtain ⟨position, hlen, hfirst, hshort, hone, htwo, hthree⟩ := hinside
    have hg := greenCount_le_length position
    rcases hstruct with ⟨h3, ha, ha1, _, _⟩ | ⟨h4, ha, hcases⟩ | h5
    · exact hone (by omega) ha ha1
    · apply htwo (by omega) ha
      rcases hcases with ⟨h, _, _⟩ | ⟨h, _⟩
      · exact Or.inr h
      · exact Or.inl h
    · have hthree' : greenCount position = 3 := by omega
      have hd5 : d = 5 := by omega
      subst hd5
      exact shortfall_five_not_one_mod_sixtyfour (hthree hthree') (R.node_odd _) hx ht ho hb

/-- A reversal condition occurs at some cut with two preceding cuts available. -/
theorem closed_route_has_reversal_condition_after_two
    (R : DoublingClosedRoute) (width share : Nat)
    (hs : EqualShare R width share)
    (hprim : ∀ i j, i ≤ j → j < i + R.shootCount → R.node i = R.node j → i = j)
    (hw0 : 1 ≤ width) (hw : width < R.shootCount) :
    ∃ a, ReversalCondition R width share (a + 2) := by
  obtain ⟨i, hi⟩ := closed_route_has_reversal_condition R width share hs hprim hw0 hw
  let j := i + 2 * R.shootCount
  refine ⟨j - 2, ?_⟩
  rw [show j - 2 + 2 = j by dsimp [j]; omega]
  obtain ⟨d, t, hd, rest⟩ := hi
  refine ⟨d, t, ?_, rest.1, ?_, rest.2.2⟩
  · dsimp [j]
    rw [routeUsed_period]
    exact hd
  · dsimp [j]
    have e : i + 2 * R.shootCount + width = i + width + 2 * R.shootCount := by omega
    rw [e, route_node_mul_period, route_node_mul_period]
    exact rest.2.1

/-- **Common beginning and different final red runs: no primitive closed route.** -/
theorem terminal_red_tails_no_primitive_closed_route
    (R : DoublingClosedRoute) (width share : Nat)
    (hs : EqualShare R width share)
    (hprim : ∀ i j, i ≤ j → j < i + R.shootCount → R.node i = R.node j → i = j)
    (hw0 : 1 ≤ width) (hw : width < R.shootCount)
    (hcuts : ∀ a, TerminalTailCut R width share a) : False := by
  obtain ⟨a, ha⟩ := closed_route_has_reversal_condition_after_two R width share hs hprim hw0 hw
  exact terminal_tail_cut_no_reversal R width share a (hcuts a) ha

/-- Two limbs: if their red tails differ by 2, 4, 6 or 8, the average is whole
    and the longer tail exceeds it by at most four. -/
theorem two_limb_tail_differences (smaller larger : Nat)
    (h : larger = smaller + 2 ∨ larger = smaller + 4 ∨
         larger = smaller + 6 ∨ larger = smaller + 8) :
    ∃ average, smaller + larger = 2 * average ∧ larger ≤ average + 4 := by
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨smaller + 1, by omega, by omega⟩
  · exact ⟨smaller + 2, by omega, by omega⟩
  · exact ⟨smaller + 3, by omega, by omega⟩
  · exact ⟨smaller + 4, by omega, by omega⟩

/-- Larger shortfalls: the residue of the near node modulo `2^(d+1)` determines
    the offset `t`. -/
theorem larger_shortfall_offset_unique {x y d t : Nat}
    (hy : y % 2 = 1) (hx : x = 2 ^ d * y + t) (ht : t < 2 ^ d) :
    x % 2 ^ (d + 1) = 2 ^ d + t := by
  have hy2 := Nat.div_add_mod y 2
  have hp : 0 < 2 ^ d := Nat.pow_pos (by decide)
  have hdecomp : x = 2 ^ (d + 1) * (y / 2) + (2 ^ d + t) := by
    calc
      x = 2 ^ d * y + t := hx
      _ = 2 ^ d * (2 * (y / 2) + 1) + t := by rw [← hy, hy2]
      _ = 2 ^ (d + 1) * (y / 2) + (2 ^ d + t) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_succ]
        ac_rfl
  rw [hdecomp, Nat.mul_add_mod]
  apply Nat.mod_eq_of_lt
  rw [Nat.pow_succ]
  omega

end LeanStructural
