import SameShapePlantingDistances

/-!
# RepeatedShootColoursAcrossLimbs

Pure Nat formalization (0 sorry, standard axioms only).

Routes that mix shoots and plantings, and the comparison of a route with a
shifted copy of itself.

* A route is read as a list of moves: short shoots, long shoots and plantings.
  The nodes immediately after shoots are the cuts.
* Comparing two cuts one repeated block of shoots apart, with the far cut
  given `budget` extra plantings, gives the adjusted comparison
  `P^budget (far cut)` against `P^k (near cut)`, where `k` counts the
  plantings between the two cuts.
* Sliding both cuts forward by one shoot of the same colour multiplies the
  adjusted comparison by a positive factor, up to the correction
  `s_j - s_budget`. For budget one the correction never flips the order.
* If the shoot colours of a closed route are `q` copies of one nonempty
  sequence and the route has `q` plantings in all (`q ≥ 2`), every adjusted
  comparison is an equality, each block of one copy holds exactly one
  planting, and the route returns to the same cut after one copy. So such a
  closed route is one shorter closed route with a single planting, repeated
  `q` times.
* With `2 * q` plantings in all, a spacing invariant survives every slide and
  every rise from a nonpositive comparison, and the same conclusion holds
  with two plantings in the shorter closed route.
* If each block holds at least `c - 2` plantings, the budget-`c` comparison
  reduces to the budget-two comparison.
* Worked route `R R P R R G R R R R G P`: seeds, collars, the two identical
  colour blocks `R R R R G`, and the adjusted comparisons along them.
* Limit: with three extra plantings the local comparison can reverse
  (`719` and `11`, both followed by a short shoot).
-/

namespace LeanStructural

/-! ## Iterated planting -/

theorem plantingIter_add (a b x : Nat) :
    plantingIter (a + b) x = plantingIter a (plantingIter b x) := by
  induction a with
  | zero => simp [plantingIter]
  | succ n ih =>
    rw [show n + 1 + b = (n + b) + 1 by omega, plantingIter_succ, ih, plantingIter_succ]

theorem plantingIter_succ_left (n x : Nat) :
    plantingIter (n + 1) x = plantingIter n (sprout x) := by
  rw [plantingIter_add]
  rfl

theorem plantingIter_strictMono (n : Nat) {x y : Nat} (h : x < y) :
    plantingIter n x < plantingIter n y := by
  have hx := plantingIter_formula n x
  have hy := plantingIter_formula n y
  have hp : 0 < 4 ^ n := Nat.pow_pos (by decide)
  have : 4 ^ n * (3 * x + 1) < 4 ^ n * (3 * y + 1) :=
    Nat.mul_lt_mul_of_pos_left (by omega) hp
  omega

theorem plantingIter_le_mono (n : Nat) {x y : Nat} (h : x ≤ y) :
    plantingIter n x ≤ plantingIter n y := by
  rcases Nat.lt_or_ge x y with hlt | hge
  · exact Nat.le_of_lt (plantingIter_strictMono n hlt)
  · have : x = y := by omega
    subst this
    exact Nat.le_refl _

theorem plantingIter_injective (n : Nat) {x y : Nat}
    (h : plantingIter n x = plantingIter n y) : x = y := by
  rcases Nat.lt_trichotomy x y with hlt | heq | hgt
  · have := plantingIter_strictMono n hlt; omega
  · exact heq
  · have := plantingIter_strictMono n hgt; omega

theorem plantingIter_lt_iff (n : Nat) (x y : Nat) :
    plantingIter n x < plantingIter n y ↔ x < y := by
  constructor
  · intro h
    rcases Nat.lt_or_ge x y with hlt | hge
    · exact hlt
    · have := plantingIter_le_mono n hge; omega
  · exact plantingIter_strictMono n

theorem plantingIter_le_iff (n : Nat) (x y : Nat) :
    plantingIter n x ≤ plantingIter n y ↔ x ≤ y := by
  constructor
  · intro h
    rcases Nat.lt_or_ge y x with hlt | hge
    · have := plantingIter_strictMono n hlt; omega
    · exact hge
  · exact plantingIter_le_mono n

theorem plantingIter_eq_iff (n : Nat) (x y : Nat) :
    plantingIter n x = plantingIter n y ↔ x = y :=
  ⟨plantingIter_injective n, fun h => by rw [h]⟩

/-- `3 * s_n + 1 = 4 ^ n`, where `s_n = P^n(0) = (4^n - 1) / 3`. -/
theorem plantingOffset_formula (n : Nat) : 3 * plantingIter n 0 + 1 = 4 ^ n := by
  have h := plantingIter_formula n 0
  omega

theorem plantingOffset_one : plantingIter 1 0 = 1 := rfl
theorem plantingOffset_two : plantingIter 2 0 = 5 := rfl

theorem plantingOffset_ge_twentyone {j : Nat} (hj : 3 ≤ j) : 21 ≤ plantingIter j 0 := by
  have h := plantingOffset_formula j
  have h64 : 4 ^ 3 ≤ 4 ^ j := Nat.pow_le_pow_right (by decide) hj
  have : 4 ^ 3 = 64 := by decide
  omega

/-! ## Shoots written as equations -/

/-- `ShootOfFactor a x y`: the shoot of factor `a` (`2` short, `4` long) leads
    from `x` to `y`, that is `3 * y + 1 = a * x`. The trunk `1` is allowed as a
    long-shoot source. -/
def ShootOfFactor (a x y : Nat) : Prop :=
  (a = 2 ∨ a = 4) ∧ 3 * y + 1 = a * x

theorem ShootOfFactor.factor_pos {a x y : Nat} (h : ShootOfFactor a x y) : 0 < a := by
  rcases h.1 with h2 | h4 <;> omega

/-- After a short shoot the node is `3` modulo `4`. -/
theorem short_shoot_output_mod_four {x y : Nat} (hx : x % 2 = 1) (h : 3 * y + 1 = 2 * x) : y % 4 = 3 := by
  have hy : y = 4 * (y / 4) + y % 4 := (Nat.div_add_mod y 4).symm
  have hx4 : x = 4 * (x / 4) + x % 4 := (Nat.div_add_mod x 4).symm
  have h1 : y % 4 < 4 := Nat.mod_lt _ (by decide)
  have h2 : x % 4 < 4 := Nat.mod_lt _ (by decide)
  have hxo : x % 4 = 1 ∨ x % 4 = 3 := by
    have : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by
      have hx2 : x = 2 * (x / 2) + 1 := by omega
      omega
    omega
  generalize hry : y % 4 = ry at *
  generalize hrx : x % 4 = rx at *
  generalize hqy : y / 4 = qy at *
  generalize hqx : x / 4 = qx at *
  subst hy hx4
  clear hry hrx hqy hqx
  rcases (show ry = 0 ∨ ry = 1 ∨ ry = 2 ∨ ry = 3 by omega) with e|e|e|e <;>
  rcases hxo with f|f <;>
  subst e <;> subst f <;> first | rfl | omega

/-- After a long shoot the node is `1` modulo `8`. -/
theorem long_shoot_output_mod_eight {x y : Nat} (hx : x % 2 = 1) (h : 3 * y + 1 = 4 * x) : y % 8 = 1 := by
  have hy : y = 8 * (y / 8) + y % 8 := (Nat.div_add_mod y 8).symm
  have hx8 : x = 8 * (x / 8) + x % 8 := (Nat.div_add_mod x 8).symm
  have h1 : y % 8 < 8 := Nat.mod_lt _ (by decide)
  have h2 : x % 8 < 8 := Nat.mod_lt _ (by decide)
  have hxo : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by
    have hx2 : x = 2 * (x / 2) + 1 := by omega
    omega
  generalize hry : y % 8 = ry at *
  generalize hrx : x % 8 = rx at *
  generalize hqy : y / 8 = qy at *
  generalize hqx : x / 8 = qx at *
  subst hy hx8
  clear hry hrx hqy hqx
  rcases (show ry = 0 ∨ ry = 1 ∨ ry = 2 ∨ ry = 3 ∨ ry = 4 ∨ ry = 5 ∨ ry = 6 ∨ ry = 7 by omega) with e|e|e|e|e|e|e|e <;>
  rcases hxo with f|f|f|f <;>
  subst e <;> subst f <;> first | rfl | omega
/-- A planted seed of an odd bearer is `5` modulo `8`. -/
theorem planted_mod_eight {z : Nat} (hz : z % 2 = 1) : sprout z % 8 = 5 := by
  unfold sprout
  have hz8 : z = 8 * (z / 8) + z % 8 := (Nat.div_add_mod z 8).symm
  have hzo : z % 8 = 1 ∨ z % 8 = 3 ∨ z % 8 = 5 ∨ z % 8 = 7 := by
    have hx2 : z = 2 * (z / 2) + 1 := by omega
    have : z % 8 < 8 := Nat.mod_lt _ (by decide)
    omega
  generalize hrz : z % 8 = rz at *
  generalize hqz : z / 8 = qz at *
  subst hz8
  clear hrz hqz
  rcases hzo with f|f|f|f <;> subst f <;> omega
theorem plantingIter_pos_mod_eight {n z : Nat} (hn : 1 ≤ n) (hz : z % 2 = 1) :
    plantingIter n z % 8 = 5 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [plantingIter_succ]
  have hm := plantingIter_odd m z hz
  exact planted_mod_eight hm

/-- A node immediately after a shoot is never `5` modulo `8`. -/
def AfterShoot (y : Nat) : Prop := y % 8 ≠ 5

theorem shoot_output_after_shoot {a x y : Nat} (hx : x % 2 = 1)
    (h : ShootOfFactor a x y) : AfterShoot y := by
  obtain ⟨ha, he⟩ := h
  unfold AfterShoot
  have h8 : y = 8 * (y / 8) + y % 8 := (Nat.div_add_mod y 8).symm
  rcases ha with h2 | h4
  · subst h2
    have h4m := short_shoot_output_mod_four hx he
    have h4' : y = 4 * (y / 4) + y % 4 := (Nat.div_add_mod y 4).symm
    omega
  · subst h4
    have := long_shoot_output_mod_eight hx he
    omega

/-! ## The adjusted comparison and its slide -/

/-- Auxiliary expansion of the far side after the next shoot. -/
theorem nine_planting_shoot {a c h y v v' : Nat}
    (hv : v = plantingIter h y) (hv' : 3 * v' + 1 = a * v) :
    9 * plantingIter c v' + 3 + 4 ^ c * a = 4 ^ (c + h) * (a * (3 * y + 1)) := by
  subst hv
  have fv : 3 * plantingIter c v' + 1 = 4 ^ c * (a * plantingIter h y) := by
    rw [plantingIter_formula, hv']
  have fy : 3 * plantingIter h y + 1 = 4 ^ h * (3 * y + 1) := plantingIter_formula h y
  have t3 : 3 * (4 ^ c * (a * plantingIter h y)) + 4 ^ c * a =
      4 ^ c * (a * (3 * plantingIter h y + 1)) := by
    simp only [Nat.mul_add, Nat.mul_one]
    ac_rfl
  have t2 : 4 ^ c * (a * (3 * plantingIter h y + 1)) = 4 ^ (c + h) * (a * (3 * y + 1)) := by
    rw [fy, Nat.pow_add]
    ac_rfl
  omega

/-- Sliding identity, written without subtraction. Budget `c`, count `k`
    between the cuts, `b` plantings before the next shoot at the near cut,
    `h` plantings before the next shoot at the far cut, new count `j`. -/
theorem slide_matched_identity {a c k b h j x y u v u' v' : Nat}
    (hj : j + b = k + h)
    (hu : u = plantingIter b x) (hv : v = plantingIter h y)
    (hu' : 3 * u' + 1 = a * u) (hv' : 3 * v' + 1 = a * v) :
    3 * plantingIter c v' + a * (4 ^ h * plantingIter k x + plantingIter c 0) =
      3 * plantingIter j u' + a * (4 ^ h * plantingIter c y + plantingIter j 0) := by
  have far := nine_planting_shoot (a := a) (c := c) hv hv'
  have near := nine_planting_shoot (a := a) (c := j) hu hu'
  have fkx : 3 * plantingIter k x + 1 = 4 ^ k * (3 * x + 1) := plantingIter_formula k x
  have fcy : 3 * plantingIter c y + 1 = 4 ^ c * (3 * y + 1) := plantingIter_formula c y
  have sc := plantingOffset_formula c
  have sj := plantingOffset_formula j
  -- X : a * 4^h * (3 P^k x + 1) = 4^(k+h) * (a * (3x+1))
  have X : a * (4 ^ h * (3 * plantingIter k x + 1)) = 4 ^ (k + h) * (a * (3 * x + 1)) := by
    rw [fkx, Nat.pow_add]; ac_rfl
  have X' : 4 ^ (k + h) * (a * (3 * x + 1)) = 4 ^ (j + b) * (a * (3 * x + 1)) := by rw [hj]
  have Y : a * (4 ^ h * (3 * plantingIter c y + 1)) = 4 ^ (c + h) * (a * (3 * y + 1)) := by
    rw [fcy, Nat.pow_add]; ac_rfl
  have SC : a * (3 * plantingIter c 0 + 1) = 4 ^ c * a := by rw [sc]; ac_rfl
  have SJ : a * (3 * plantingIter j 0 + 1) = 4 ^ j * a := by rw [sj]; ac_rfl
  have eX : 3 * (a * (4 ^ h * plantingIter k x)) + a * 4 ^ h = a * (4 ^ h * (3 * plantingIter k x + 1)) := by
    simp only [Nat.mul_add, Nat.mul_one]; ac_rfl
  have eY : 3 * (a * (4 ^ h * plantingIter c y)) + a * 4 ^ h = a * (4 ^ h * (3 * plantingIter c y + 1)) := by
    simp only [Nat.mul_add, Nat.mul_one]; ac_rfl
  have eSC : 3 * (a * plantingIter c 0) + a = a * (3 * plantingIter c 0 + 1) := by
    simp only [Nat.mul_add, Nat.mul_one]; ac_rfl
  have eSJ : 3 * (a * plantingIter j 0) + a = a * (3 * plantingIter j 0 + 1) := by
    simp only [Nat.mul_add, Nat.mul_one]; ac_rfl
  simp only [Nat.mul_add]
  omega

/-- The adjusted comparison is even when both cuts are odd: both sides are odd. -/
theorem adjusted_sides_odd {c k x y : Nat} (hx : x % 2 = 1) (hy : y % 2 = 1) :
    plantingIter c y % 2 = 1 ∧ plantingIter k x % 2 = 1 :=
  ⟨plantingIter_odd c y hy, plantingIter_odd k x hx⟩

/-- **Budget one: a positive adjusted comparison stays positive after a slide.** -/
theorem budget_one_slide_keeps_positive {a k b h j x y u v u' v' : Nat}
    (ha : 0 < a) (hx : x % 2 = 1) (hy : y % 2 = 1)
    (hj : j + b = k + h)
    (hu : u = plantingIter b x) (hv : v = plantingIter h y)
    (hu' : 3 * u' + 1 = a * u) (hv' : 3 * v' + 1 = a * v)
    (hpos : plantingIter k x < plantingIter 1 y) :
    plantingIter j u' < plantingIter 1 v' := by
  have hid := slide_matched_identity (a := a) (c := 1) hj hu hv hu' hv'
  rw [plantingOffset_one] at hid
  have hLy := plantingIter_odd 1 y hy
  have hRx := plantingIter_odd k x hx
  -- difference at least 2
  have hgap : plantingIter k x + 2 ≤ plantingIter 1 y := by omega
  have h4 : 1 ≤ 4 ^ h := Nat.one_le_pow _ _ (by decide)
  have hmul : 4 ^ h * (plantingIter k x + 2) ≤ 4 ^ h * plantingIter 1 y :=
    Nat.mul_le_mul_left _ hgap
  rw [Nat.mul_add] at hmul
  have h2 : 4 ^ h * 2 = 2 * 4 ^ h := Nat.mul_comm _ _
  -- a * (4^h * L + s_j) ≥ a * (4^h * R + 1) + a
  have hbr : 4 ^ h * plantingIter k x + 1 + 1 ≤ 4 ^ h * plantingIter 1 y + plantingIter j 0 := by
    omega
  have hbr' : a * (4 ^ h * plantingIter k x + 1) + a ≤
      a * (4 ^ h * plantingIter 1 y + plantingIter j 0) := by
    have := Nat.mul_le_mul_left a hbr
    rw [Nat.mul_add] at this
    omega
  -- hid: 3 L' + a (4^h R + 1) = 3 R' + a (4^h L + s_j)
  generalize plantingIter 1 v' = L' at *
  generalize plantingIter j u' = R' at *
  generalize a * (4 ^ h * plantingIter k x + 1) = AR at *
  generalize a * (4 ^ h * plantingIter 1 y + plantingIter j 0) = AL at *
  omega

/-- **Section 2, sign preserved while one route is one planting ahead.**
    With no plantings between a cut and its next shoot on either side, and the
    count staying at one, a negative adjusted comparison stays negative. -/
theorem one_planting_ahead_slide_keeps_negative {a x y x' y' : Nat}
    (ha : 0 < a) (hx : x % 2 = 1) (hy : y % 2 = 1)
    (hx' : 3 * x' + 1 = a * x) (hy' : 3 * y' + 1 = a * y)
    (hneg : plantingIter 1 y < plantingIter 1 x) :
    plantingIter 1 y' < plantingIter 1 x' := by
  have hid := slide_matched_identity (a := a) (c := 1) (k := 1) (b := 0) (h := 0) (j := 1)
    (x := x) (y := y) (u := x) (v := y) (u' := x') (v' := y')
    (by omega) (by rfl) (by rfl) hx' hy'
  rw [plantingOffset_one] at hid
  have hLy := plantingIter_odd 1 y hy
  have hRx := plantingIter_odd 1 x hx
  have hgap : plantingIter 1 y + 2 ≤ plantingIter 1 x := by omega
  simp only [Nat.pow_zero, Nat.one_mul] at hid
  have hbr : a * (plantingIter 1 y + 1) + a ≤ a * (plantingIter 1 x + 1) := by
    have := Nat.mul_le_mul_left a (show plantingIter 1 y + 1 + 1 ≤ plantingIter 1 x + 1 by omega)
    rw [Nat.mul_add] at this
    omega
  generalize plantingIter 1 y' = L' at *
  generalize plantingIter 1 x' = R' at *
  generalize a * (plantingIter 1 y + 1) = AL at *
  generalize a * (plantingIter 1 x + 1) = AR at *
  omega

/-- **Section 2, sign preserved while one route is one planting ahead (positive side).** -/
theorem one_planting_ahead_slide_keeps_positive {a x y x' y' : Nat}
    (ha : 0 < a) (hx : x % 2 = 1) (hy : y % 2 = 1)
    (hx' : 3 * x' + 1 = a * x) (hy' : 3 * y' + 1 = a * y)
    (hpos : plantingIter 1 x < plantingIter 1 y) :
    plantingIter 1 x' < plantingIter 1 y' :=
  budget_one_slide_keeps_positive (b := 0) (h := 0) (k := 1) (j := 1)
    ha hx hy (by omega) rfl rfl hx' hy' hpos

/-- **Section 2: the adjusted comparison `P(y) - x` is even**, since both nodes are odd. -/
theorem adjusted_comparison_even {x y : Nat} (hx : x % 2 = 1) (hy : y % 2 = 1) :
    (sprout y + x) % 2 = 0 := by
  unfold sprout; omega

/-- The one-planting-ahead comparison identity. -/
theorem one_planting_ahead_identity {a x y x' y' : Nat}
    (hx' : 3 * x' + 1 = a * x) (hy' : 3 * y' + 1 = a * y) :
    3 * sprout y' + a * (x + 1) = 3 * x' + a * sprout y := by
  have hid := slide_matched_identity (a := a) (c := 1) (k := 0) (b := 0) (h := 0) (j := 0)
    (x := x) (y := y) (u := x) (v := y) (u' := x') (v' := y')
    (by omega) (by rfl) (by rfl) hx' hy'
  have s0 : plantingIter 0 0 = 0 := rfl
  rw [s0, plantingOffset_one] at hid
  simpa [plantingIter, sprout] using hid

/-- **Exactly one factor of two for a short shoot, exactly two for a long shoot.**
    If `P(y) = x + 1 + 3 * t`, the new adjusted comparison is `a * t`.
    Since `P(y) - x` is even, `t` is odd, so `a * t` has exactly the factors of
    two of `a`: one for a short shoot, two for a long shoot. -/
theorem one_planting_ahead_exact_doublings {a x y x' y' t : Nat}
    (hx' : 3 * x' + 1 = a * x) (hy' : 3 * y' + 1 = a * y)
    (hx : x % 2 = 1) (hy : y % 2 = 1)
    (ht : sprout y = x + 1 + 3 * t) :
    sprout y' = x' + a * t ∧ t % 2 = 1 := by
  have hid := one_planting_ahead_identity hx' hy'
  have e : a * sprout y = a * (x + 1) + 3 * (a * t) := by
    rw [ht]
    simp only [Nat.mul_add, Nat.mul_one]
    ac_rfl
  have h3 : 3 * sprout y' = 3 * (x' + a * t) := by
    rw [Nat.mul_add]
    omega
  have hsy : sprout y % 2 = 1 := by
    unfold sprout; omega
  refine ⟨by omega, ?_⟩
  -- sprout y - x even, so 1 + 3t even, 3t odd, t odd
  omega

/-! ## Equality of the adjusted comparison -/

/-- A node that is a planted seed of an odd node is `5` modulo `8`. -/
theorem eq_plantingIter_cancel {n : Nat} {x y : Nat}
    (h : plantingIter n x = plantingIter n y) : x = y :=
  plantingIter_injective n h

/-- **Budget one: `P(y) = P^k(x)` at cuts forces `k = 1` and `x = y`.** -/
theorem budget_one_equal_forces_one_planting {k x y : Nat}
    (hx : x % 2 = 1) (hy : y % 2 = 1)
    (hxa : AfterShoot x) (hya : AfterShoot y)
    (heq : sprout y = plantingIter k x) :
    k = 1 ∧ x = y := by
  match k with
  | 0 =>
    exfalso
    -- x = P(y) is a planted seed
    have hx5 : x % 8 = 5 := by
      have : x = sprout y := heq.symm
      rw [this]
      exact planted_mod_eight hy
    exact hxa hx5
  | 1 =>
    have hyx : sprout y = sprout x := heq
    have : y = x := by unfold sprout at hyx; omega
    exact ⟨rfl, this.symm⟩
  | m + 2 =>
    exfalso
    -- P(y) = P(P^(m+1)(x)), so y = P^(m+1)(x), a planted seed
    have h1 : sprout y = sprout (plantingIter (m + 1) x) := by
      rw [heq, show m + 2 = (m + 1) + 1 by omega, plantingIter_succ]; rfl
    have hy' : y = plantingIter (m + 1) x := by
      unfold sprout at h1
      omega
    have : y % 8 = 5 := by
      rw [hy']
      exact plantingIter_pos_mod_eight (by omega) hx
    exact hya this

/-- **Budget two: `P^2(y) = P^k(x)` at cuts forces `k = 2` and `x = y`.** -/
theorem budget_two_equal_forces_two_plantings {k x y : Nat}
    (hx : x % 2 = 1) (hy : y % 2 = 1)
    (hxa : AfterShoot x) (hya : AfterShoot y)
    (heq : plantingIter 2 y = plantingIter k x) :
    k = 2 ∧ x = y := by
  match k with
  | 0 =>
    exfalso
    have hx5 : x % 8 = 5 := by
      have : x = plantingIter 2 y := heq.symm
      rw [this]
      exact plantingIter_pos_mod_eight (by omega) hy
    exact hxa hx5
  | 1 =>
    exfalso
    -- P^2(y) = P(x) so P(y) = x
    have h1 : plantingIter 1 (sprout y) = plantingIter 1 x := heq
    have h2 : sprout y = x := plantingIter_injective 1 h1
    have : x = sprout y := h2.symm
    have hx5 : x % 8 = 5 := by rw [this]; exact planted_mod_eight hy
    exact hxa hx5
  | 2 =>
    exact ⟨rfl, (plantingIter_injective 2 heq).symm⟩
  | m + 3 =>
    exfalso
    have h1 : plantingIter 2 y = plantingIter 2 (plantingIter (m + 1) x) := by
      rw [heq, show m + 3 = 2 + (m + 1) by omega, plantingIter_add]
    have hy' : y = plantingIter (m + 1) x := plantingIter_injective 2 h1
    have : y % 8 = 5 := by
      rw [hy']
      exact plantingIter_pos_mod_eight (by omega) hx
    exact hya this

/-! ## Combining comparisons around a closed route -/

/-- Sum of the planting counts `cnt 0 + ... + cnt (n - 1)`. -/
def countSum (cnt : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => countSum cnt n + cnt n

theorem countSum_succ (cnt : Nat → Nat) (n : Nat) :
    countSum cnt (n + 1) = countSum cnt n + cnt n := rfl

/-- Strict combination: if every block comparison is strict, the accumulated
    comparison after `n` blocks is strict. -/
theorem combine_strict (budget : Nat) (node cnt : Nat → Nat) (n : Nat)
    (hstep : ∀ i, i < n → plantingIter (cnt i) (node i) < plantingIter budget (node (i + 1)))
    (hn : 1 ≤ n) :
    plantingIter (countSum cnt n) (node 0) < plantingIter (budget * n) (node n) := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have h0 := hstep 0 (by omega)
      simpa [countSum, Nat.mul_one] using h0
    | succ m' =>
      have ihm := ih (fun i hi => hstep i (by omega)) (by omega)
      have hlast := hstep (m' + 1) (by omega)
      -- apply P^(budget * (m'+1)) to hlast
      have h1 : plantingIter (budget * (m' + 1)) (plantingIter (cnt (m' + 1)) (node (m' + 1))) <
          plantingIter (budget * (m' + 1)) (plantingIter budget (node (m' + 2))) :=
        plantingIter_strictMono _ hlast
      rw [← plantingIter_add, ← plantingIter_add] at h1
      -- apply P^(cnt (m'+1)) to ihm
      have h2 : plantingIter (cnt (m' + 1)) (plantingIter (countSum cnt (m' + 1)) (node 0)) <
          plantingIter (cnt (m' + 1)) (plantingIter (budget * (m' + 1)) (node (m' + 1))) :=
        plantingIter_strictMono _ ihm
      rw [← plantingIter_add, ← plantingIter_add] at h2
      have e1 : cnt (m' + 1) + countSum cnt (m' + 1) = countSum cnt (m' + 2) := by
        have hc := countSum_succ cnt (m' + 1); rw [show m' + 2 = m' + 1 + 1 from rfl, hc]; omega
      have e2 : cnt (m' + 1) + budget * (m' + 1) = budget * (m' + 1) + cnt (m' + 1) := by omega
      have e3 : budget * (m' + 1) + budget = budget * (m' + 2) := by
        have hm := Nat.mul_succ budget (m' + 1); have hm2 := Nat.mul_succ budget m'; omega
      rw [e1] at h2
      rw [e2] at h2
      rw [e3] at h1
      exact Nat.lt_trans h2 h1

/-- Weak combination with one strict block: the accumulated comparison is strict. -/
theorem combine_weak_with_one_strict (budget : Nat) (node cnt : Nat → Nat) (n : Nat)
    (hstep : ∀ i, i < n → plantingIter (cnt i) (node i) ≤ plantingIter budget (node (i + 1)))
    (s : Nat) (hs : s < n)
    (hstrict : plantingIter (cnt s) (node s) < plantingIter budget (node (s + 1))) :
    plantingIter (countSum cnt n) (node 0) < plantingIter (budget * n) (node n) := by
  -- induction on n, tracking whether the strict block has been passed
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hsm : s < m
    · -- strict block is before the last block
      have ihm := ih (fun i hi => hstep i (by omega)) hsm
      have hlast := hstep m (by omega)
      have h1 : plantingIter (budget * m) (plantingIter (cnt m) (node m)) ≤
          plantingIter (budget * m) (plantingIter budget (node (m + 1))) :=
        plantingIter_le_mono _ hlast
      rw [← plantingIter_add, ← plantingIter_add] at h1
      have h2 : plantingIter (cnt m) (plantingIter (countSum cnt m) (node 0)) <
          plantingIter (cnt m) (plantingIter (budget * m) (node m)) :=
        plantingIter_strictMono _ ihm
      rw [← plantingIter_add, ← plantingIter_add] at h2
      have e1 : cnt m + countSum cnt m = countSum cnt (m + 1) := by rw [countSum_succ]; omega
      have e2 : cnt m + budget * m = budget * m + cnt m := by omega
      have e3 : budget * m + budget = budget * (m + 1) := by rw [Nat.mul_succ]
      rw [e1] at h2
      rw [e2] at h2
      rw [e3] at h1
      exact Nat.lt_of_lt_of_le h2 h1
    · -- the strict block is the last block: s = m
      have hsm' : s = m := by omega
      subst hsm'
      cases s with
      | zero =>
        have h0 := hstrict
        simpa [countSum, Nat.mul_one] using h0
      | succ s' =>
        -- earlier blocks weak: prove weak accumulation
        have weak : ∀ t, t ≤ s' + 1 →
            plantingIter (countSum cnt t) (node 0) ≤ plantingIter (budget * t) (node t) := by
          intro t
          induction t with
          | zero => intro _; simp [countSum]
          | succ t iht =>
            intro ht
            have ihw := iht (by omega)
            have hlast := hstep t (by omega)
            have h1 : plantingIter (budget * t) (plantingIter (cnt t) (node t)) ≤
                plantingIter (budget * t) (plantingIter budget (node (t + 1))) :=
              plantingIter_le_mono _ hlast
            rw [← plantingIter_add, ← plantingIter_add] at h1
            have h2 : plantingIter (cnt t) (plantingIter (countSum cnt t) (node 0)) ≤
                plantingIter (cnt t) (plantingIter (budget * t) (node t)) :=
              plantingIter_le_mono _ ihw
            rw [← plantingIter_add, ← plantingIter_add] at h2
            have e1 : cnt t + countSum cnt t = countSum cnt (t + 1) := by rw [countSum_succ]; omega
            have e2 : cnt t + budget * t = budget * t + cnt t := by omega
            have e3 : budget * t + budget = budget * (t + 1) := by rw [Nat.mul_succ]
            rw [e1] at h2
            rw [e2] at h2
            rw [e3] at h1
            exact Nat.le_trans h2 h1
        have ihw := weak (s' + 1) (by omega)
        have hlast := hstrict
        have h1 : plantingIter (budget * (s' + 1)) (plantingIter (cnt (s' + 1)) (node (s' + 1))) <
            plantingIter (budget * (s' + 1)) (plantingIter budget (node (s' + 2))) :=
          plantingIter_strictMono _ hlast
        rw [← plantingIter_add, ← plantingIter_add] at h1
        have h2 : plantingIter (cnt (s' + 1)) (plantingIter (countSum cnt (s' + 1)) (node 0)) ≤
            plantingIter (cnt (s' + 1)) (plantingIter (budget * (s' + 1)) (node (s' + 1))) :=
          plantingIter_le_mono _ ihw
        rw [← plantingIter_add, ← plantingIter_add] at h2
        have e1 : cnt (s' + 1) + countSum cnt (s' + 1) = countSum cnt (s' + 2) := by
          have hc := countSum_succ cnt (s' + 1); rw [show s' + 2 = s' + 1 + 1 from rfl, hc]; omega
        have e2 : cnt (s' + 1) + budget * (s' + 1) = budget * (s' + 1) + cnt (s' + 1) := by omega
        have e3 : budget * (s' + 1) + budget = budget * (s' + 2) := by have hm := Nat.mul_succ budget (s' + 1); have hm2 := Nat.mul_succ budget s'; omega
        rw [e1] at h2
        rw [e2] at h2
        rw [e3] at h1
        exact Nat.lt_of_le_of_lt h2 h1

/-- If every block comparison is weak and the accumulated comparison is not strict,
    then every block comparison is an equality. -/
theorem combine_all_equal (budget : Nat) (node cnt : Nat → Nat) (n : Nat)
    (hstep : ∀ i, i < n → plantingIter (cnt i) (node i) ≤ plantingIter budget (node (i + 1)))
    (hnot : ¬ plantingIter (countSum cnt n) (node 0) < plantingIter (budget * n) (node n)) :
    ∀ i, i < n → plantingIter (cnt i) (node i) = plantingIter budget (node (i + 1)) := by
  intro i hi
  have hle := hstep i hi
  by_cases heq : plantingIter (cnt i) (node i) = plantingIter budget (node (i + 1))
  · exact heq
  · exfalso
    have hstrict : plantingIter (cnt i) (node i) < plantingIter budget (node (i + 1)) := by omega
    exact hnot (combine_weak_with_one_strict budget node cnt n hstep i hi hstrict)

/-! ## Closed routes whose shoot colours repeat once per planting -/

/-- A closed route of shoots and plantings, read at its cuts (nodes immediately
    after shoots). `cut i` is the node at cut `i`, `gap i` counts the plantings
    strictly between cut `i` and cut `i + blockLength`, and `before i` counts the
    plantings between cut `i` and the next shoot. The shoot colours repeat with
    period `blockLength`, and there are `copies` copies. -/
structure RepeatedColourRoute where
  copies : Nat
  blockLength : Nat
  cut : Nat → Nat
  gap : Nat → Nat
  before : Nat → Nat
  factor : Nat → Nat
  copies_ge_two : 2 ≤ copies
  block_nonempty : 1 ≤ blockLength
  cut_odd : ∀ i, cut i % 2 = 1
  cut_after_shoot : ∀ i, AfterShoot (cut i)
  cut_period : ∀ i, cut (i + copies * blockLength) = cut i
  gap_period : ∀ i, gap (i + copies * blockLength) = gap i
  before_period : ∀ i, before (i + copies * blockLength) = before i
  factor_period : ∀ i, factor (i + blockLength) = factor i
  factor_shoot : ∀ i, factor i = 2 ∨ factor i = 4
  /-- The shoot after the plantings that follow cut `i` leads to cut `i + 1`. -/
  shoot_step : ∀ i, 3 * cut (i + 1) + 1 = factor i * plantingIter (before i) (cut i)
  /-- Sliding the block window by one shoot. -/
  gap_slide : ∀ i, gap (i + 1) + before i = gap i + before (i + blockLength)

/-- The adjusted comparison at cut `i` with budget `c`:
    `P^c (cut (i + blockLength))` against `P^(gap i) (cut i)`. -/
def ComparisonPositive (R : RepeatedColourRoute) (c i : Nat) : Prop :=
  plantingIter (R.gap i) (R.cut i) < plantingIter c (R.cut (i + R.blockLength))

def ComparisonNegative (R : RepeatedColourRoute) (c i : Nat) : Prop :=
  plantingIter c (R.cut (i + R.blockLength)) < plantingIter (R.gap i) (R.cut i)

def ComparisonEqual (R : RepeatedColourRoute) (c i : Nat) : Prop :=
  plantingIter c (R.cut (i + R.blockLength)) = plantingIter (R.gap i) (R.cut i)

/-- Budget one: positivity passes from one cut to the next. -/
theorem route_positive_slide (R : RepeatedColourRoute) (i : Nat)
    (hpos : ComparisonPositive R 1 i) : ComparisonPositive R 1 (i + 1) := by
  unfold ComparisonPositive at *
  have hfar : i + 1 + R.blockLength = (i + R.blockLength) + 1 := by omega
  rw [hfar]
  have hs1 := R.shoot_step i
  have hs2 := R.shoot_step (i + R.blockLength)
  have hf := R.factor_period i
  rw [hf] at hs2
  have hfac : 0 < R.factor i := by rcases R.factor_shoot i with h | h <;> omega
  exact budget_one_slide_keeps_positive (a := R.factor i) (k := R.gap i)
    (b := R.before i) (h := R.before (i + R.blockLength)) (j := R.gap (i + 1))
    (x := R.cut i) (y := R.cut (i + R.blockLength))
    (u := plantingIter (R.before i) (R.cut i))
    (v := plantingIter (R.before (i + R.blockLength)) (R.cut (i + R.blockLength)))
    (u' := R.cut (i + 1)) (v' := R.cut ((i + R.blockLength) + 1))
    hfac (R.cut_odd i) (R.cut_odd _)
    (R.gap_slide i) rfl rfl hs1 hs2 hpos

theorem route_positive_forward (R : RepeatedColourRoute) (i : Nat) :
    ∀ d, ComparisonPositive R 1 i → ComparisonPositive R 1 (i + d) := by
  intro d
  induction d with
  | zero => intro h; simpa using h
  | succ d ih =>
    intro h
    have := route_positive_slide R (i + d) (ih h)
    rw [show i + (d + 1) = (i + d) + 1 by omega]
    exact this

/-- Positivity anywhere gives positivity everywhere on the closed route. -/
theorem route_positive_everywhere (R : RepeatedColourRoute) (i : Nat)
    (hpos : ComparisonPositive R 1 i) : ∀ j, ComparisonPositive R 1 j := by
  intro j
  let N := R.copies * R.blockLength
  have hN : 1 ≤ N := by
    have := R.copies_ge_two
    have := R.block_nonempty
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  -- move i forward to a copy of j that is at least j
  have hper : ∀ t, ComparisonPositive R 1 (j + t * N) ↔ ComparisonPositive R 1 j := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      unfold ComparisonPositive at *
      have e1 : j + (t + 1) * N = (j + t * N) + N := by
        rw [Nat.succ_mul]; omega
      have e2 : (j + t * N) + N + R.blockLength = ((j + t * N) + R.blockLength) + N := by omega
      rw [e1, e2]
      unfold N
      rw [R.cut_period, R.cut_period, R.gap_period]
      exact ih
  -- find t with j + t*N ≥ i
  obtain ⟨t, ht⟩ : ∃ t, i ≤ j + t * N := by
    refine ⟨i, ?_⟩
    have : i ≤ i * N := Nat.le_mul_of_pos_right i hN
    omega
  have hstart : ComparisonPositive R 1 (j + t * N) := by
    have := route_positive_forward R i (j + t * N - i) hpos
    rw [show i + (j + t * N - i) = j + t * N by omega] at this
    exact this
  exact (hper t).mp hstart

/-- Reversed weak combination with one strict block. -/
theorem combine_reverse_weak_with_one_strict (budget : Nat) (node cnt : Nat → Nat) (n : Nat)
    (hstep : ∀ i, i < n → plantingIter budget (node (i + 1)) ≤ plantingIter (cnt i) (node i))
    (s : Nat) (hs : s < n)
    (hstrict : plantingIter budget (node (s + 1)) < plantingIter (cnt s) (node s)) :
    plantingIter (budget * n) (node n) < plantingIter (countSum cnt n) (node 0) := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hsm : s < m
    · have ihm := ih (fun i hi => hstep i (by omega)) hsm
      have hlast := hstep m (by omega)
      have h1 : plantingIter (budget * m) (plantingIter budget (node (m + 1))) ≤
          plantingIter (budget * m) (plantingIter (cnt m) (node m)) :=
        plantingIter_le_mono _ hlast
      rw [← plantingIter_add, ← plantingIter_add] at h1
      have h2 : plantingIter (cnt m) (plantingIter (budget * m) (node m)) <
          plantingIter (cnt m) (plantingIter (countSum cnt m) (node 0)) :=
        plantingIter_strictMono _ ihm
      rw [← plantingIter_add, ← plantingIter_add] at h2
      have e1 : cnt m + countSum cnt m = countSum cnt (m + 1) := by rw [countSum_succ]; omega
      have e3 : budget * m + budget = budget * (m + 1) := by rw [Nat.mul_succ]
      have e4 : budget * m + cnt m = cnt m + budget * m := by omega
      rw [e3] at h1
      rw [e1] at h2
      rw [e4] at h1
      exact Nat.lt_of_le_of_lt h1 h2
    · have hsm' : s = m := by omega
      subst hsm'
      cases s with
      | zero =>
        have h0 := hstrict
        simpa [countSum, Nat.mul_one] using h0
      | succ s' =>
        have weak : ∀ t, t ≤ s' + 1 →
            plantingIter (budget * t) (node t) ≤ plantingIter (countSum cnt t) (node 0) := by
          intro t
          induction t with
          | zero => intro _; simp [countSum]
          | succ t iht =>
            intro ht
            have ihw := iht (by omega)
            have hlast := hstep t (by omega)
            have h1 : plantingIter (budget * t) (plantingIter budget (node (t + 1))) ≤
                plantingIter (budget * t) (plantingIter (cnt t) (node t)) :=
              plantingIter_le_mono _ hlast
            rw [← plantingIter_add, ← plantingIter_add] at h1
            have h2 : plantingIter (cnt t) (plantingIter (budget * t) (node t)) ≤
                plantingIter (cnt t) (plantingIter (countSum cnt t) (node 0)) :=
              plantingIter_le_mono _ ihw
            rw [← plantingIter_add, ← plantingIter_add] at h2
            have e1 : cnt t + countSum cnt t = countSum cnt (t + 1) := by rw [countSum_succ]; omega
            have e3 : budget * t + budget = budget * (t + 1) := by rw [Nat.mul_succ]
            have e4 : budget * t + cnt t = cnt t + budget * t := by omega
            rw [e3] at h1
            rw [e1] at h2
            rw [e4] at h1
            exact Nat.le_trans h1 h2
        have ihw := weak (s' + 1) (by omega)
        have hlast := hstrict
        have h1 : plantingIter (budget * (s' + 1)) (plantingIter budget (node (s' + 2))) <
            plantingIter (budget * (s' + 1)) (plantingIter (cnt (s' + 1)) (node (s' + 1))) :=
          plantingIter_strictMono _ hlast
        rw [← plantingIter_add, ← plantingIter_add] at h1
        have h2 : plantingIter (cnt (s' + 1)) (plantingIter (budget * (s' + 1)) (node (s' + 1))) ≤
            plantingIter (cnt (s' + 1)) (plantingIter (countSum cnt (s' + 1)) (node 0)) :=
          plantingIter_le_mono _ ihw
        rw [← plantingIter_add, ← plantingIter_add] at h2
        have e1 : cnt (s' + 1) + countSum cnt (s' + 1) = countSum cnt (s' + 2) := by
          have hc := countSum_succ cnt (s' + 1)
          rw [show s' + 2 = s' + 1 + 1 from rfl, hc]; omega
        have e3 : budget * (s' + 1) + budget = budget * (s' + 2) := by
          have hm := Nat.mul_succ budget (s' + 1); have hm2 := Nat.mul_succ budget s'; omega
        have e4 : budget * (s' + 1) + cnt (s' + 1) = cnt (s' + 1) + budget * (s' + 1) := by omega
        rw [e3] at h1
        rw [e1] at h2
        rw [e4] at h1
        exact Nat.lt_of_lt_of_le h1 h2

/-- The block cuts: block `t` starts at cut `start + t * blockLength`. -/
def blockCut (R : RepeatedColourRoute) (start t : Nat) : Nat :=
  R.cut (start + t * R.blockLength)

def blockGap (R : RepeatedColourRoute) (start t : Nat) : Nat :=
  R.gap (start + t * R.blockLength)

theorem blockCut_succ (R : RepeatedColourRoute) (start t : Nat) :
    blockCut R start (t + 1) = R.cut (start + t * R.blockLength + R.blockLength) := by
  unfold blockCut
  rw [Nat.succ_mul]
  congr 1
  omega

theorem blockCut_copies (R : RepeatedColourRoute) (start : Nat) :
    blockCut R start R.copies = blockCut R start 0 := by
  unfold blockCut
  rw [Nat.zero_mul, Nat.add_zero]
  exact R.cut_period start

/-- **Budget one, closed route: every adjusted comparison is an equality.**
    The hypothesis `hsum` says the plantings in the `copies` blocks add up to
    the total number of plantings, which equals `copies`. -/
theorem budget_one_closed_route_all_equal (R : RepeatedColourRoute)
    (hsum : ∀ start, countSum (blockGap R start) R.copies = R.copies) :
    ∀ i, ComparisonEqual R 1 i := by
  intro i
  -- no comparison is positive
  have hnpos : ¬ ComparisonPositive R 1 i := by
    intro hpos
    have hall := route_positive_everywhere R i hpos
    have hstep : ∀ t, t < R.copies →
        plantingIter (blockGap R i t) (blockCut R i t) <
          plantingIter 1 (blockCut R i (t + 1)) := by
      intro t _
      have := hall (i + t * R.blockLength)
      unfold ComparisonPositive at this
      unfold blockGap blockCut
      rw [Nat.succ_mul]
      have e : i + (t * R.blockLength + R.blockLength) = i + t * R.blockLength + R.blockLength := by omega
      rw [e]
      exact this
    have hcomb := combine_strict 1 (blockCut R i) (blockGap R i) R.copies hstep (by
      have := R.copies_ge_two; omega)
    rw [hsum i, blockCut_copies, Nat.one_mul] at hcomb
    exact Nat.lt_irrefl _ hcomb
  -- no comparison is negative
  have hnneg : ¬ ComparisonNegative R 1 i := by
    intro hneg
    -- then every comparison is ≤, and this one is strict in the weak sense
    have hweak : ∀ j, plantingIter 1 (R.cut (j + R.blockLength)) ≤ plantingIter (R.gap j) (R.cut j) := by
      intro j
      by_cases hp : ComparisonPositive R 1 j
      · exact absurd (route_positive_everywhere R j hp i) hnpos
      · unfold ComparisonPositive at hp
        omega
    have hstep : ∀ t, t < R.copies →
        plantingIter 1 (blockCut R i (t + 1)) ≤
          plantingIter (blockGap R i t) (blockCut R i t) := by
      intro t _
      have := hweak (i + t * R.blockLength)
      unfold blockGap blockCut
      rw [Nat.succ_mul]
      have e : i + (t * R.blockLength + R.blockLength) = i + t * R.blockLength + R.blockLength := by omega
      rw [e]
      exact this
    have hstrict : plantingIter 1 (blockCut R i (0 + 1)) <
        plantingIter (blockGap R i 0) (blockCut R i 0) := by
      unfold ComparisonNegative at hneg
      unfold blockGap blockCut
      rw [Nat.succ_mul, Nat.zero_mul]
      simpa using hneg
    have hcomb := combine_reverse_weak_with_one_strict 1 (blockCut R i) (blockGap R i) R.copies
      hstep 0 (by have := R.copies_ge_two; omega) hstrict
    rw [hsum i, blockCut_copies, Nat.one_mul] at hcomb
    exact Nat.lt_irrefl _ hcomb
  unfold ComparisonEqual ComparisonPositive ComparisonNegative at *
  omega


/-- **One planting per copy: every block of one copy holds exactly one planting,
    and the route returns to the same cut after one copy.** -/
theorem budget_one_closed_route_one_planting_and_return (R : RepeatedColourRoute)
    (hsum : ∀ start, countSum (blockGap R start) R.copies = R.copies) :
    ∀ i, R.gap i = 1 ∧ R.cut (i + R.blockLength) = R.cut i := by
  intro i
  have heq := budget_one_closed_route_all_equal R hsum i
  unfold ComparisonEqual at heq
  have h := budget_one_equal_forces_one_planting (k := R.gap i)
    (x := R.cut i) (y := R.cut (i + R.blockLength))
    (R.cut_odd i) (R.cut_odd _) (R.cut_after_shoot i) (R.cut_after_shoot _) heq
  exact ⟨h.1, h.2.symm⟩

/-- The route returns to the same cut after one copy, at every cut. -/
theorem budget_one_closed_route_returns_after_one_copy (R : RepeatedColourRoute)
    (hsum : ∀ start, countSum (blockGap R start) R.copies = R.copies) (i : Nat) :
    R.cut (i + R.blockLength) = R.cut i :=
  (budget_one_closed_route_one_planting_and_return R hsum i).2

/-- Every block of one copy holds exactly one planting. -/
theorem budget_one_closed_route_block_has_one_planting (R : RepeatedColourRoute)
    (hsum : ∀ start, countSum (blockGap R start) R.copies = R.copies) (i : Nat) :
    R.gap i = 1 :=
  (budget_one_closed_route_one_planting_and_return R hsum i).1

/-! ## Worked route `R R P R R G R R R R G P` -/

/-- The shoot and planting moves of the worked route. -/
inductive RouteMove where
  | shortShoot
  | longShoot
  | planting
  deriving DecidableEq, Repr

def applyRouteMove : RouteMove → Nat → Option Nat
  | RouteMove.shortShoot, n => shortShoot n
  | RouteMove.longShoot, n =>
      if n % 2 = 1 ∧ n % 3 = 1 then some ((4 * n - 1) / 3) else none
  | RouteMove.planting, n => some (sprout n)

def followRoute : List RouteMove → Nat → Option Nat
  | [], n => some n
  | m :: rest, n => (applyRouteMove m n).bind (followRoute rest)

def workedRoute : List RouteMove :=
  [RouteMove.shortShoot, RouteMove.shortShoot, RouteMove.planting,
   RouteMove.shortShoot, RouteMove.shortShoot, RouteMove.longShoot,
   RouteMove.shortShoot, RouteMove.shortShoot, RouteMove.shortShoot, RouteMove.shortShoot,
   RouteMove.longShoot, RouteMove.planting]

theorem worked_route_nodes :
    followRoute workedRoute 4353173 = some 4831397 ∧
    followRoute (workedRoute.take 2) 4353173 = some 1934743 ∧
    followRoute (workedRoute.take 3) 4353173 = some 7738973 ∧
    followRoute (workedRoute.take 6) 4353173 = some 4586057 ∧
    followRoute (workedRoute.take 11) 4353173 = some 1207849 := by
  decide

theorem worked_route_shapes :
    followWord [SegmentStep.shortStep, SegmentStep.shortStep, SegmentStep.longStep,
      SegmentStep.shortStep] 4353173 = some 1719771 ∧
    isVine 1719771 ∧
    followWord [SegmentStep.shortStep, SegmentStep.shortStep, SegmentStep.longStep,
      SegmentStep.shortStep] 4831397 = some 1908699 ∧
    isVine 1908699 := by
  unfold isVine; decide

theorem worked_route_middle_shape :
    followWord [SegmentStep.shortStep, SegmentStep.shortStep, SegmentStep.longStep,
      SegmentStep.shortStep, SegmentStep.shortStep, SegmentStep.shortStep,
      SegmentStep.shortStep, SegmentStep.longStep, SegmentStep.longStep,
      SegmentStep.shortStep] 7738973 = some 1073643 ∧
    isVine 1073643 := by
  unfold isVine; decide

/-- Both planting positions are collars: the bearer is followed on its limb by a
    long shoot and then a short shoot into the vine. -/
theorem worked_route_collars :
    isLongShootSource 1934743 ∧ longShootRaw 1934743 = 2579657 ∧
    shortShootRaw 2579657 = 1719771 ∧ isVine 1719771 ∧
    isLongShootSource 1207849 ∧ longShootRaw 1207849 = 1610465 ∧
    shortShootRaw 1610465 = 1073643 ∧ isVine 1073643 := by
  unfold isVine isLongShootSource; decide

/-- Table rows: seeds `557 + 1944 j` and `653093 + 1417176 j`. -/
theorem worked_route_table_rows :
    557 + 1944 * 2239 = 4353173 ∧
    557 + 1944 * 2485 = 4831397 ∧
    653093 + 1417176 * 5 = 7738973 := by
  decide

/-- The matching rows of the whole progression. -/
theorem worked_route_progression (m : Nat) :
    557 + 1944 * (2239 + 59049 * m) = 4353173 + 114791256 * m ∧
    653093 + 1417176 * (5 + 144 * m) = 7738973 + 204073344 * m ∧
    557 + 1944 * (2485 + 65536 * m) = 4831397 + 127401984 * m := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.mul_add, ← Nat.mul_assoc]; omega
  · rw [Nat.mul_add, ← Nat.mul_assoc]; omega
  · rw [Nat.mul_add, ← Nat.mul_assoc]; omega

/-- Adjusted comparisons along the two copies of `R R R R G`:
    `232884, 155256, 103504, 414016, 276010, 184006, 245340, 245340`. -/
theorem worked_route_adjusted_comparisons :
    4586057 - 4353173 = 232884 ∧
    3057371 - 2902115 = 155256 ∧
    2038247 - 1934743 = 103504 ∧
    sprout 2038247 - 7738973 = 414016 ∧
    sprout 1358831 - 5159315 = 276010 ∧
    sprout 905887 - 3439543 = 184006 ∧
    sprout 1207849 - 4586057 = 245340 ∧
    4831397 - 4586057 = 245340 := by
  decide

/-- The colours with the planting marks set aside are two copies of `R R R R G`. -/
theorem worked_route_two_colour_copies :
    workedRoute.filter (fun m => m != RouteMove.planting) =
      [RouteMove.shortShoot, RouteMove.shortShoot, RouteMove.shortShoot, RouteMove.shortShoot,
       RouteMove.longShoot,
       RouteMove.shortShoot, RouteMove.shortShoot, RouteMove.shortShoot, RouteMove.shortShoot,
       RouteMove.longShoot] := by
  decide

/-! ## Limit at three extra plantings -/

/-- **With three extra plantings the local comparison can reverse.**
    `719` and `11` both take a short shoot, to `479` and `7`. -/
theorem three_extra_plantings_local_reversal :
    plantingIter 3 11 - 719 = 6 ∧
    shortShoot 719 = some 479 ∧
    shortShoot 11 = some 7 ∧
    plantingIter 3 7 < 479 := by
  decide

/-! ## Two plantings per copy -/

/-- Positive adjusted comparison with budget two that satisfies the spacing invariant. -/
def TwoPlantingInvariant (k D : Nat) : Prop :=
  0 < D ∧
  ((k = 0 ∧ 6 ≤ D ∧ D % 8 ≠ 0) ∨
   (k = 1 ∧ 24 ≤ D ∧ D % 8 = 0) ∨
   (2 ≤ k ∧ 32 ≤ D ∧ D % 32 = 0))

/-- **Budget two slide identity**, without subtraction:
    `3 * P^2(v') + a * (4^h * P^k(x) + 5) = 3 * P^j(u') + a * (4^h * P^2(y) + s_j)`. -/
theorem budget_two_slide_identity {a k b h j x y u v u' v' : Nat}
    (hj : j + b = k + h)
    (hu : u = plantingIter b x) (hv : v = plantingIter h y)
    (hu' : 3 * u' + 1 = a * u) (hv' : 3 * v' + 1 = a * v) :
    3 * plantingIter 2 v' + a * (4 ^ h * plantingIter k x + 5) =
      3 * plantingIter j u' + a * (4 ^ h * plantingIter 2 y + plantingIter j 0) := by
  have hid := slide_matched_identity (c := 2) hj hu hv hu' hv'
  rwa [plantingOffset_two] at hid

theorem sub_mod_eight_ne_zero {a b : Nat} (hle : b ≤ a) (ha : a % 8 = 5)
    (hb : b % 8 = 1 ∨ b % 8 = 3 ∨ b % 8 = 7) : (a - b) % 8 ≠ 0 := by
  have ea : a = 8 * (a / 8) + a % 8 := (Nat.div_add_mod a 8).symm
  have eb : b = 8 * (b / 8) + b % 8 := (Nat.div_add_mod b 8).symm
  rcases hb with h | h | h
  · have : (a - b) % 8 = 4 := by omega
    omega
  · have : (a - b) % 8 = 2 := by omega
    omega
  · have : (a - b) % 8 = 6 := by omega
    omega

theorem odd_after_shoot_mod_eight {x : Nat} (hx : x % 2 = 1) (ha : AfterShoot x) :
    x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 7 := by
  unfold AfterShoot at ha
  have h8 : x = 8 * (x / 8) + x % 8 := (Nat.div_add_mod x 8).symm
  have hlt : x % 8 < 8 := Nat.mod_lt _ (by decide)
  omega

theorem planting_two_of_after_shoot_mod_thirtytwo {y : Nat} (hy : y % 2 = 1) (ha : AfterShoot y) :
    plantingIter 2 y % 32 = 21 := by
  have hc := odd_after_shoot_mod_eight hy ha
  have hy8 : y = 8 * (y / 8) + y % 8 := (Nat.div_add_mod y 8).symm
  have hp : plantingIter 2 y = 16 * y + 5 := by
    simp [plantingIter, sprout]
    omega
  rw [hp]
  have h32 : 16 * y + 5 = 32 * (4 * (y / 8)) + (16 * (y % 8) + 5) := by omega
  rcases hc with h | h | h
  · rw [h] at h32; rw [h32]; omega
  · rw [h] at h32; rw [h32]; omega
  · rw [h] at h32; rw [h32]; omega

theorem plantingIter_two_formula (y : Nat) : plantingIter 2 y = 16 * y + 5 := by
  simp [plantingIter, sprout]
  omega

/-- For `k ≥ 2`, `P^k(x) ≡ 21 (mod 32)` when `x` is odd. -/
theorem plantingIter_ge_two_mod_thirtytwo {k x : Nat} (hk : 2 ≤ k) (hx : x % 2 = 1) :
    plantingIter k x % 32 = 21 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = 2 + m := ⟨k - 2, by omega⟩
  rw [plantingIter_add, plantingIter_two_formula]
  have hm := plantingIter_odd m x hx
  have hz : plantingIter m x = 2 * (plantingIter m x / 2) + 1 := by omega
  rw [hz]
  have h32 : 16 * (2 * (plantingIter m x / 2) + 1) + 5 =
      32 * (plantingIter m x / 2) + 21 := by omega
  rw [h32]
  omega

theorem plantingIter_one_mod_eight {x : Nat} (hx : x % 2 = 1) :
    plantingIter 1 x % 8 = 5 :=
  plantingIter_pos_mod_eight (by omega) hx

/-- Positive budget-two differences inherit the spacing of the invariant,
    except the lower bounds. -/
theorem budget_two_positive_spacing {k x y : Nat}
    (hx : x % 2 = 1) (hy : y % 2 = 1)
    (hxa : AfterShoot x) (hya : AfterShoot y)
    (hpos : plantingIter k x < plantingIter 2 y) :
    (k = 0 → (plantingIter 2 y - plantingIter k x) % 8 ≠ 0) ∧
    (k = 1 → (plantingIter 2 y - plantingIter k x) % 8 = 0) ∧
    (2 ≤ k → (plantingIter 2 y - plantingIter k x) % 32 = 0) := by
  have hL := planting_two_of_after_shoot_mod_thirtytwo hy hya
  refine ⟨?_, ?_, ?_⟩
  · intro hk
    subst hk
    have hc := odd_after_shoot_mod_eight hx hxa
    simp [plantingIter] at hpos ⊢
    -- P^2(y) ≡ 21 (mod 32), x ≡ 1, 3 or 7 (mod 8)
    have hL8 : plantingIter 2 y % 8 = 5 := by
      have := hL
      omega
    exact sub_mod_eight_ne_zero (Nat.le_of_lt hpos) hL8 hc
  · intro hk
    subst hk
    have hR := plantingIter_one_mod_eight hx
    have hL8 : plantingIter 2 y % 8 = 5 := by omega
    omega
  · intro hk
    have hR := plantingIter_ge_two_mod_thirtytwo hk hx
    omega

/-- If the old budget-two comparison is positive with difference `D`, and the new
    comparison has difference `Dn`, then `3 * Dn + 5 * a = a * (4^h * D + s_j)`. -/
theorem budget_two_difference_relation {a k b h j x y u v u' v' D Dn : Nat}
    (hj : j + b = k + h)
    (hu : u = plantingIter b x) (hv : v = plantingIter h y)
    (hu' : 3 * u' + 1 = a * u) (hv' : 3 * v' + 1 = a * v)
    (hD : plantingIter 2 y = plantingIter k x + D)
    (hDn : plantingIter 2 v' = plantingIter j u' + Dn) :
    3 * Dn + 5 * a = a * (4 ^ h * D + plantingIter j 0) := by
  have hid := budget_two_slide_identity (a := a) hj hu hv hu' hv'
  rw [hDn, Nat.mul_add, hD] at hid
  have e1 : a * (4 ^ h * (plantingIter k x + D) + plantingIter j 0) =
      a * (4 ^ h * plantingIter k x) + a * (4 ^ h * D + plantingIter j 0) := by
    rw [Nat.mul_add]
    simp only [Nat.mul_add]
    ac_rfl
  have e2 : a * (4 ^ h * plantingIter k x + 5) = a * (4 ^ h * plantingIter k x) + a * 5 := by
    rw [Nat.mul_add]
  rw [e1, e2] at hid
  have e3 : a * 5 = 5 * a := Nat.mul_comm _ _
  omega

theorem plantingOffset_ge_five_of_two_le {j : Nat} (hj : 2 ≤ j) : 5 ≤ plantingIter j 0 := by
  have h := plantingOffset_formula j
  have h16 : 4 ^ 2 ≤ 4 ^ j := Nat.pow_le_pow_right (by decide) hj
  have : 4 ^ 2 = 16 := by decide
  omega

theorem twoPlantingInvariant_difference_ge_six {k D : Nat}
    (hinv : TwoPlantingInvariant k D) : 6 ≤ D := by
  obtain ⟨_, h⟩ := hinv
  rcases h with ⟨_, h6, _⟩ | ⟨_, h24, _⟩ | ⟨_, h32, _⟩ <;> omega

/-- Under the budget-two invariant, a slide keeps the comparison positive. -/
theorem budget_two_slide_keeps_positive {a k b h j x y u v u' v' D Dn : Nat}
    (ha : 0 < a)
    (hj : j + b = k + h)
    (hu : u = plantingIter b x) (hv : v = plantingIter h y)
    (hu' : 3 * u' + 1 = a * u) (hv' : 3 * v' + 1 = a * v)
    (hD : plantingIter 2 y = plantingIter k x + D)
    (hDn : plantingIter 2 v' = plantingIter j u' + Dn)
    (hinv : TwoPlantingInvariant k D) :
    0 < Dn := by
  have hrel := budget_two_difference_relation hj hu hv hu' hv' hD hDn
  have h6 := twoPlantingInvariant_difference_ge_six hinv
  have h4 : 1 ≤ 4 ^ h := Nat.one_le_pow _ _ (by decide)
  have hM : 6 ≤ 4 ^ h * D := by
    have := Nat.mul_le_mul h4 h6
    omega
  have hbr : 6 ≤ 4 ^ h * D + plantingIter j 0 := by omega
  have hmul : a * 6 ≤ a * (4 ^ h * D + plantingIter j 0) := Nat.mul_le_mul_left a hbr
  have : a * 6 = 6 * a := Nat.mul_comm _ _
  omega

/-- A positive new budget-two comparison has the spacing required by its new count. -/
theorem budget_two_new_spacing {j u' v' : Nat}
    (hu'odd : u' % 2 = 1) (hv'odd : v' % 2 = 1)
    (hu'a : AfterShoot u') (hv'a : AfterShoot v')
    (hpos : plantingIter j u' < plantingIter 2 v') :
    (j = 0 → (plantingIter 2 v' - plantingIter j u') % 8 ≠ 0) ∧
    (j = 1 → (plantingIter 2 v' - plantingIter j u') % 8 = 0) ∧
    (2 ≤ j → (plantingIter 2 v' - plantingIter j u') % 32 = 0) :=
  budget_two_positive_spacing hu'odd hv'odd hu'a hv'a hpos

theorem positive_multiple_of_thirtytwo_ge {n : Nat} (hn : 0 < n) (hd : n % 32 = 0) : 32 ≤ n := by
  have : n = 32 * (n / 32) := by omega
  have : 1 ≤ n / 32 := by omega
  omega

theorem positive_multiple_of_eight_ge {n : Nat} (hn : 0 < n) (hd : n % 8 = 0) : 8 ≤ n := by
  have : 1 ≤ n / 8 := by omega
  omega

theorem even_of_odd_sub {a b : Nat} (hle : b ≤ a) (ha : a % 2 = 1) (hb : b % 2 = 1) :
    (a - b) % 2 = 0 := by
  omega

/-- `M = 4^h * D` is a multiple of 8 and at least 24 when the new count is one,
    under the budget-two invariant. -/
theorem budget_two_new_count_one_M {k b h D : Nat}
    (hj : 1 + b = k + h)
    (hDodd : D % 2 = 0)
    (hinv : TwoPlantingInvariant k D)
    :
    (4 ^ h * D) % 8 = 0 ∧ 24 ≤ 4 ^ h * D := by
  have h6 := twoPlantingInvariant_difference_ge_six hinv
  by_cases hh : h = 0
  · subst hh
    have hk : 1 ≤ k := by omega
    simp only [Nat.pow_zero, Nat.one_mul]
    obtain ⟨_, hcases⟩ := hinv
    rcases hcases with ⟨hk0, _, _⟩ | ⟨hk1, h24, h8⟩ | ⟨hk2, h32, h32d⟩
    · omega
    · exact ⟨h8, h24⟩
    · exact ⟨by omega, by omega⟩
  · have hh1 : 1 ≤ h := by omega
    have h4 : 4 ≤ 4 ^ h := by
      have := Nat.pow_le_pow_right (n := 4) (by decide) hh1
      simpa using this
    have hM : 24 ≤ 4 ^ h * D := by
      have := Nat.mul_le_mul h4 h6
      omega
    -- 4^h * even is divisible by 8
    have hDe : D = 2 * (D / 2) := by omega
    have hpow : 4 ^ h = 4 * 4 ^ (h - 1) := by
      obtain ⟨t, ht⟩ : ∃ t, h = t + 1 := ⟨h - 1, by omega⟩
      rw [ht, Nat.pow_succ]
      exact Nat.mul_comm _ _
    have h8 : 4 ^ h * D = 8 * (4 ^ (h - 1) * (D / 2)) := by
      calc 4 ^ h * D = (4 * 4 ^ (h - 1)) * (2 * (D / 2)) := by rw [hpow, ← hDe]
        _ = 8 * (4 ^ (h - 1) * (D / 2)) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm (4 ^ (h - 1)) 2]
          rw [← Nat.mul_assoc]
    constructor
    · rw [h8]
      omega
    · exact hM

/-- If `M` is a multiple of 8, at least 24, and `M - 4` is divisible by 3, then `M ≥ 40`. -/
theorem multiple_eight_ge_forty {M : Nat} (h8 : M % 8 = 0) (h24 : 24 ≤ M)
    (h3 : (M - 4) % 3 = 0) : 40 ≤ M := by
  have hM : M = 8 * (M / 8) := by omega
  by_cases h : 40 ≤ M
  · exact h
  · -- M = 24 or 32
    have : M = 24 ∨ M = 32 := by omega
    rcases this with hM24 | hM32
    · rw [hM24] at h3; omega
    · rw [hM32] at h3; omega

theorem three_dvd_of_two_or_four_mul {a n : Nat} (ha : a = 2 ∨ a = 4) (h : 3 ∣ a * n) : 3 ∣ n := by
  rcases ha with rfl | rfl
  · exact Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 3 2) h
  · exact Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 3 4) h

/-- **New count one: the new difference is at least 24.** -/
theorem budget_two_new_count_one_lower {a k b h D Dn : Nat}
    (ha : a = 2 ∨ a = 4)
    (hj : 1 + b = k + h)
    (hDodd : D % 2 = 0)
    (hinv : TwoPlantingInvariant k D)
    (hrel : 3 * Dn + 5 * a = a * (4 ^ h * D + 1))
    (hDn : 0 < Dn) :
    24 ≤ Dn := by
  have hM := budget_two_new_count_one_M hj hDodd hinv
  let M := 4 ^ h * D
  have hM8 : M % 8 = 0 := hM.1
  have hM24 : 24 ≤ M := hM.2
  have hrel' : 3 * Dn + 5 * a = a * (M + 1) := hrel
  have hprod : a * (M - 4) = 3 * Dn := by
    have : a * (M + 1) = a * (M - 4) + a * 5 := by
      rw [← Nat.mul_add]
      congr 1
      omega
    have : a * 5 = 5 * a := Nat.mul_comm _ _
    omega
  have hdiv : 3 ∣ a * (M - 4) := ⟨Dn, hprod⟩
  have h3 : 3 ∣ M - 4 := three_dvd_of_two_or_four_mul ha hdiv
  have h3' : (M - 4) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3
  have hM40 : 40 ≤ M := multiple_eight_ge_forty hM8 hM24 h3'
  have ha2 : 2 ≤ a := by rcases ha with rfl | rfl <;> omega
  have hmul : 2 * (M - 4) ≤ a * (M - 4) := Nat.mul_le_mul_right _ ha2
  have : 2 * 36 ≤ 2 * (M - 4) := Nat.mul_le_mul_left 2 (by omega)
  omega

/-- **New count zero: the scaled difference `M = 4^h * D` is not 8.** -/
theorem budget_two_new_count_zero_M_ne_eight {k b h D : Nat}
    (hj : 0 + b = k + h)
    (hDeven : D % 2 = 0)
    (hinv : TwoPlantingInvariant k D)
    (hnot8 : k = 0 → D % 8 ≠ 0) :
    6 ≤ 4 ^ h * D ∧ 4 ^ h * D ≠ 8 := by
  have h6 := twoPlantingInvariant_difference_ge_six hinv
  have h4 : 1 ≤ 4 ^ h := Nat.one_le_pow _ _ (by decide)
  have hM : 6 ≤ 4 ^ h * D := by
    have := Nat.mul_le_mul h4 h6
    omega
  refine ⟨hM, ?_⟩
  intro hM8
  by_cases hh : h = 0
  · subst hh
    simp only [Nat.pow_zero, Nat.one_mul] at hM8
    -- j = 0 and h = 0 gives b = k
    by_cases hk : k = 0
    · have := hnot8 hk
      rw [hM8] at this
      exact this (by decide)
    · obtain ⟨_, hcases⟩ := hinv
      rcases hcases with ⟨hk0, _, _⟩ | ⟨hk1, h24, _⟩ | ⟨hk2, h32, _⟩
      · exact hk hk0
      · omega
      · omega
  · have hh1 : 1 ≤ h := by omega
    have h4' : 4 ≤ 4 ^ h := by
      have := Nat.pow_le_pow_right (n := 4) (by decide) hh1
      simpa using this
    have : 24 ≤ 4 ^ h * D := by
      have := Nat.mul_le_mul h4' h6
      omega
    omega

/-- **New count zero: the new difference is at least 6.** -/
theorem budget_two_new_count_zero_lower {a M Dn : Nat}
    (ha : a = 2 ∨ a = 4)
    (hMeven : M % 2 = 0)
    (hM6 : 6 ≤ M) (hM8 : M ≠ 8)
    (hrel : 3 * Dn + 5 * a = a * M)
    (hDn : 0 < Dn) :
    6 ≤ Dn := by
  have hprod : a * (M - 5) = 3 * Dn := by
    have : a * M = a * (M - 5) + a * 5 := by
      rw [← Nat.mul_add]
      congr 1
      omega
    have : a * 5 = 5 * a := Nat.mul_comm _ _
    omega
  have hdiv : 3 ∣ a * (M - 5) := ⟨Dn, hprod⟩
  have h3 : 3 ∣ M - 5 := three_dvd_of_two_or_four_mul ha hdiv
  have hge : 1 ≤ M - 5 := by omega
  have hne3 : M - 5 ≠ 3 := by omega
  have h9 : 9 ≤ M - 5 := by
    obtain ⟨t, ht⟩ := h3
    -- M - 5 is odd, so t is odd
    have hodd : (M - 5) % 2 = 1 := by omega
    have htodd : t % 2 = 1 := by
      rw [ht] at hodd
      omega
    omega
  have ha2 : 2 ≤ a := by rcases ha with rfl | rfl <;> omega
  have hmul : 2 * (M - 5) ≤ a * (M - 5) := Nat.mul_le_mul_right _ ha2
  have : 2 * 9 ≤ 2 * (M - 5) := Nat.mul_le_mul_left 2 h9
  omega

/-- **Budget two: the spacing invariant survives a slide.** -/
theorem budget_two_slide_keeps_invariant {a k b h j x y u v u' v' D Dn : Nat}
    (ha : a = 2 ∨ a = 4)
    (hj : j + b = k + h)
    (hu : u = plantingIter b x) (hv : v = plantingIter h y)
    (hu' : 3 * u' + 1 = a * u) (hv' : 3 * v' + 1 = a * v)
    (hD : plantingIter 2 y = plantingIter k x + D)
    (hDn : plantingIter 2 v' = plantingIter j u' + Dn)
    (hinv : TwoPlantingInvariant k D)
    (hx : x % 2 = 1) (hy : y % 2 = 1)
    (hxa : AfterShoot x) (hya : AfterShoot y)
    (hu'odd : u' % 2 = 1) (hv'odd : v' % 2 = 1)
    (hu'a : AfterShoot u') (hv'a : AfterShoot v') :
    TwoPlantingInvariant j Dn := by
  have hapos : 0 < a := by rcases ha with rfl | rfl <;> omega
  have hpos := budget_two_slide_keeps_positive hapos hj hu hv hu' hv' hD hDn hinv
  have hrel := budget_two_difference_relation hj hu hv hu' hv' hD hDn
  have hspacing := budget_two_positive_spacing hx hy hxa hya (show plantingIter k x < plantingIter 2 y by
    have := hinv.1; omega)
  have hnewsp := budget_two_new_spacing hu'odd hv'odd hu'a hv'a (show plantingIter j u' < plantingIter 2 v' by omega)
  have hDeven : D % 2 = 0 := by
    have hLy := plantingIter_odd 2 y hy
    have hRx := plantingIter_odd k x hx
    omega
  unfold TwoPlantingInvariant
  refine ⟨hpos, ?_⟩
  by_cases hj0 : j = 0
  · subst hj0
    have hDeq : plantingIter 2 y - plantingIter k x = D := by omega
    have hnot : k = 0 → D % 8 ≠ 0 := fun hk => by have := hspacing.1 hk; rwa [hDeq] at this
    have hM := budget_two_new_count_zero_M_ne_eight (k := k) (b := b) (h := h) (D := D)
      (by omega) hDeven hinv hnot
    have hrel0 : 3 * Dn + 5 * a = a * (4 ^ h * D) := by
      have s0 : plantingIter 0 0 = 0 := rfl
      rw [s0, Nat.add_zero] at hrel
      exact hrel
    have hMeven : (4 ^ h * D) % 2 = 0 := by
      by_cases hh : h = 0
      · subst hh; simpa using hDeven
      · have : 4 ^ h = 4 * 4 ^ (h - 1) := by
          obtain ⟨t, ht⟩ : ∃ t, h = t + 1 := ⟨h - 1, by omega⟩
          rw [ht, Nat.pow_succ, Nat.mul_comm]
          simp
        rw [this, Nat.mul_assoc]
        omega
    have h6 := budget_two_new_count_zero_lower ha hMeven hM.1 hM.2 hrel0 hpos
    have hsp0 := hnewsp.1 rfl
    have hDne : plantingIter 2 v' - plantingIter 0 u' = Dn := by omega
    rw [hDne] at hsp0
    exact Or.inl ⟨rfl, h6, hsp0⟩
  · by_cases hj1 : j = 1
    · subst hj1
      have hrel1 : 3 * Dn + 5 * a = a * (4 ^ h * D + 1) := by
        rwa [plantingOffset_one] at hrel
      have h24 := budget_two_new_count_one_lower (b := b) ha (by omega) hDeven hinv hrel1 hpos
      have hsp1 := hnewsp.2.1 rfl
      have hDne : plantingIter 2 v' - plantingIter 1 u' = Dn := by omega
      rw [hDne] at hsp1
      exact Or.inr (Or.inl ⟨rfl, h24, hsp1⟩)
    · have hj2 : 2 ≤ j := by omega
      have hsp2 := hnewsp.2.2 hj2
      have hDne : plantingIter 2 v' - plantingIter j u' = Dn := by omega
      rw [hDne] at hsp2
      have h32 := positive_multiple_of_thirtytwo_ge hpos hsp2
      exact Or.inr (Or.inr ⟨hj2, h32, hsp2⟩)

/-- Relation when the old budget-two comparison is nonpositive:
    `P^k(x) = P^2(y) + E`. -/
theorem budget_two_reverse_relation {a k b h j x y u v u' v' E Dn : Nat}
    (hj : j + b = k + h)
    (hu : u = plantingIter b x) (hv : v = plantingIter h y)
    (hu' : 3 * u' + 1 = a * u) (hv' : 3 * v' + 1 = a * v)
    (hE : plantingIter k x = plantingIter 2 y + E)
    (hDn : plantingIter 2 v' = plantingIter j u' + Dn) :
    3 * Dn + a * (4 ^ h * E + 5) = a * plantingIter j 0 := by
  have hid := budget_two_slide_identity (a := a) hj hu hv hu' hv'
  rw [hDn, Nat.mul_add, hE] at hid
  have e1 : a * (4 ^ h * (plantingIter 2 y + E) + 5) =
      a * (4 ^ h * plantingIter 2 y) + a * (4 ^ h * E + 5) := by
    rw [Nat.mul_add]
    simp only [Nat.mul_add]
    ac_rfl
  have e2 : a * (4 ^ h * plantingIter 2 y + plantingIter j 0) =
      a * (4 ^ h * plantingIter 2 y) + a * plantingIter j 0 := by
    rw [Nat.mul_add]
  rw [e1, e2] at hid
  omega

/-- **A rise from a nonpositive budget-two comparison lands in the invariant.** -/
theorem budget_two_rise_lands_in_invariant {a k b h j x y u v u' v' E Dn : Nat}
    (ha : a = 2 ∨ a = 4)
    (hj : j + b = k + h)
    (hu : u = plantingIter b x) (hv : v = plantingIter h y)
    (hu' : 3 * u' + 1 = a * u) (hv' : 3 * v' + 1 = a * v)
    (hE : plantingIter k x = plantingIter 2 y + E)
    (hDn : plantingIter 2 v' = plantingIter j u' + Dn)
    (hpos : 0 < Dn)
    (hu'odd : u' % 2 = 1) (hv'odd : v' % 2 = 1)
    (hu'a : AfterShoot u') (hv'a : AfterShoot v') :
    TwoPlantingInvariant j Dn := by
  have hrel := budget_two_reverse_relation hj hu hv hu' hv' hE hDn
  have ha_pos : 0 < a := by rcases ha with rfl | rfl <;> omega
  -- s_j > 5, so j ≥ 3
  have hsj : 5 < plantingIter j 0 := by
    have : a * 5 < a * plantingIter j 0 := by
      have hposprod : 0 < a * (4 ^ h * E + 5) := Nat.mul_pos ha_pos (by omega)
      have h5 : a * 5 ≤ a * (4 ^ h * E + 5) := Nat.mul_le_mul_left a (by omega)
      omega
    exact Nat.lt_of_mul_lt_mul_left this
  have hj3 : 3 ≤ j := by
    by_cases hjle : j ≤ 2
    · have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases this with rfl | rfl | rfl
      · have : plantingIter 0 0 = 0 := rfl
        omega
      · rw [plantingOffset_one] at hsj; omega
      · rw [plantingOffset_two] at hsj; omega
    · omega
  have hnewsp := budget_two_new_spacing hu'odd hv'odd hu'a hv'a
    (show plantingIter j u' < plantingIter 2 v' by omega)
  have hsp2 := hnewsp.2.2 (by omega)
  have hDne : plantingIter 2 v' - plantingIter j u' = Dn := by omega
  rw [hDne] at hsp2
  have h32 := positive_multiple_of_thirtytwo_ge hpos hsp2
  exact ⟨hpos, Or.inr (Or.inr ⟨by omega, h32, hsp2⟩)⟩

/-- Budget two: the invariant passes from one cut to the next. -/
theorem route_budget_two_invariant_slide (R : RepeatedColourRoute) (i D Dn : Nat)
    (hD : plantingIter 2 (R.cut (i + R.blockLength)) = plantingIter (R.gap i) (R.cut i) + D)
    (hDn : plantingIter 2 (R.cut (i + 1 + R.blockLength)) =
      plantingIter (R.gap (i + 1)) (R.cut (i + 1)) + Dn)
    (hinv : TwoPlantingInvariant (R.gap i) D) :
    TwoPlantingInvariant (R.gap (i + 1)) Dn := by
  have hfar : i + 1 + R.blockLength = (i + R.blockLength) + 1 := by omega
  rw [hfar] at hDn
  have hs1 := R.shoot_step i
  have hs2 := R.shoot_step (i + R.blockLength)
  rw [R.factor_period i] at hs2
  have hu'odd : R.cut (i + 1) % 2 = 1 := R.cut_odd _
  have hv'odd : R.cut ((i + R.blockLength) + 1) % 2 = 1 := R.cut_odd _
  exact budget_two_slide_keeps_invariant (a := R.factor i)
    (R.factor_shoot i) (R.gap_slide i) rfl rfl hs1 hs2 hD hDn hinv
    (R.cut_odd i) (R.cut_odd _) (R.cut_after_shoot i) (R.cut_after_shoot _)
    hu'odd hv'odd (R.cut_after_shoot _) (R.cut_after_shoot _)

def BudgetTwoInvariantAt (R : RepeatedColourRoute) (i : Nat) : Prop :=
  ∃ D, plantingIter 2 (R.cut (i + R.blockLength)) = plantingIter (R.gap i) (R.cut i) + D ∧
    TwoPlantingInvariant (R.gap i) D

/-- If the old budget-two comparison is positive with difference `D` and the new
    comparison is nonpositive, with `Rnew = Lnew + E`, then
    `5 * a = 3 * E + a * (4^h * D + s_j)`. -/
theorem budget_two_positive_to_nonpositive_relation {a k b h j x y u v u' v' D E : Nat}
    (hj : j + b = k + h)
    (hu : u = plantingIter b x) (hv : v = plantingIter h y)
    (hu' : 3 * u' + 1 = a * u) (hv' : 3 * v' + 1 = a * v)
    (hD : plantingIter 2 y = plantingIter k x + D)
    (hE : plantingIter j u' = plantingIter 2 v' + E) :
    5 * a = 3 * E + a * (4 ^ h * D + plantingIter j 0) := by
  have hid := budget_two_slide_identity (a := a) hj hu hv hu' hv'
  rw [hE, Nat.mul_add, hD] at hid
  have e1 : a * (4 ^ h * (plantingIter k x + D) + plantingIter j 0) =
      a * (4 ^ h * plantingIter k x) + a * (4 ^ h * D + plantingIter j 0) := by
    rw [Nat.mul_add]
    simp only [Nat.mul_add]
    ac_rfl
  have e2 : a * (4 ^ h * plantingIter k x + 5) = a * (4 ^ h * plantingIter k x) + a * 5 := by
    rw [Nat.mul_add]
  omega

/-- Budget two: an invariant comparison is followed by a positive comparison. -/
theorem route_budget_two_invariant_next_positive (R : RepeatedColourRoute) (i D : Nat)
    (hD : plantingIter 2 (R.cut (i + R.blockLength)) = plantingIter (R.gap i) (R.cut i) + D)
    (hI : TwoPlantingInvariant (R.gap i) D) :
    plantingIter (R.gap (i + 1)) (R.cut (i + 1)) <
      plantingIter 2 (R.cut (i + 1 + R.blockLength)) := by
  have hfar : i + 1 + R.blockLength = (i + R.blockLength) + 1 := by omega
  have hs1 := R.shoot_step i
  have hs2 := R.shoot_step (i + R.blockLength)
  rw [R.factor_period i] at hs2
  have hapos : 0 < R.factor i := by rcases R.factor_shoot i with h | h <;> omega
  by_cases hle : plantingIter 2 (R.cut ((i + R.blockLength) + 1)) ≤
      plantingIter (R.gap (i + 1)) (R.cut (i + 1))
  · exfalso
    have hrel := budget_two_positive_to_nonpositive_relation (a := R.factor i)
      (k := R.gap i) (b := R.before i) (h := R.before (i + R.blockLength))
      (j := R.gap (i + 1)) (x := R.cut i) (y := R.cut (i + R.blockLength))
      (u := plantingIter (R.before i) (R.cut i))
      (v := plantingIter (R.before (i + R.blockLength)) (R.cut (i + R.blockLength)))
      (u' := R.cut (i + 1)) (v' := R.cut ((i + R.blockLength) + 1))
      (D := D)
      (E := plantingIter (R.gap (i + 1)) (R.cut (i + 1)) -
        plantingIter 2 (R.cut ((i + R.blockLength) + 1)))
      (R.gap_slide i) rfl rfl hs1 hs2 hD (by omega)
    have h6 := twoPlantingInvariant_difference_ge_six hI
    have h4 : 1 ≤ 4 ^ (R.before (i + R.blockLength)) := Nat.one_le_pow _ _ (by decide)
    have hM : 6 ≤ 4 ^ (R.before (i + R.blockLength)) * D := by
      have := Nat.mul_le_mul h4 h6
      omega
    have hbig : 6 * R.factor i ≤ R.factor i *
        (4 ^ (R.before (i + R.blockLength)) * D + plantingIter (R.gap (i + 1)) 0) := by
      have := Nat.mul_le_mul_left (R.factor i) (show 6 ≤
        4 ^ (R.before (i + R.blockLength)) * D + plantingIter (R.gap (i + 1)) 0 by omega)
      have hc : R.factor i * 6 = 6 * R.factor i := Nat.mul_comm _ _
      omega
    have : 5 * R.factor i < 6 * R.factor i := by omega
    omega
  · rw [hfar]
    omega

theorem route_budget_two_invariant_next (R : RepeatedColourRoute) (i : Nat)
    (hinv : BudgetTwoInvariantAt R i) : BudgetTwoInvariantAt R (i + 1) := by
  obtain ⟨D, hD, hI⟩ := hinv
  have hnext := route_budget_two_invariant_next_positive R i D hD hI
  refine ⟨plantingIter 2 (R.cut (i + 1 + R.blockLength)) -
      plantingIter (R.gap (i + 1)) (R.cut (i + 1)), by omega, ?_⟩
  exact route_budget_two_invariant_slide R i D _ hD (by omega) hI

theorem route_budget_two_invariant_forward (R : RepeatedColourRoute) (i : Nat) :
    ∀ d, BudgetTwoInvariantAt R i → BudgetTwoInvariantAt R (i + d) := by
  intro d
  induction d with
  | zero => intro h; simpa using h
  | succ d ih =>
    intro h
    have := route_budget_two_invariant_next R (i + d) (ih h)
    rw [show i + (d + 1) = (i + d) + 1 by omega]
    exact this

theorem route_budget_two_invariant_period (R : RepeatedColourRoute) (j t : Nat) :
    BudgetTwoInvariantAt R (j + t * (R.copies * R.blockLength)) ↔ BudgetTwoInvariantAt R j := by
  induction t with
  | zero => simp
  | succ t ih =>
    unfold BudgetTwoInvariantAt at *
    have e1 : j + (t + 1) * (R.copies * R.blockLength) =
        (j + t * (R.copies * R.blockLength)) + R.copies * R.blockLength := by
      rw [Nat.succ_mul]; omega
    have e2 : (j + t * (R.copies * R.blockLength)) + R.copies * R.blockLength + R.blockLength =
        ((j + t * (R.copies * R.blockLength)) + R.blockLength) + R.copies * R.blockLength := by
      omega
    rw [e1, e2, R.cut_period, R.cut_period, R.gap_period]
    exact ih

theorem route_budget_two_invariant_everywhere (R : RepeatedColourRoute) (i : Nat)
    (hinv : BudgetTwoInvariantAt R i) : ∀ j, BudgetTwoInvariantAt R j := by
  intro j
  have hN : 1 ≤ R.copies * R.blockLength := by
    have := R.copies_ge_two
    have := R.block_nonempty
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  obtain ⟨t, ht⟩ : ∃ t, i ≤ j + t * (R.copies * R.blockLength) := by
    refine ⟨i, ?_⟩
    have : i ≤ i * (R.copies * R.blockLength) := Nat.le_mul_of_pos_right i hN
    omega
  have hstart : BudgetTwoInvariantAt R (j + t * (R.copies * R.blockLength)) := by
    have := route_budget_two_invariant_forward R i
      (j + t * (R.copies * R.blockLength) - i) hinv
    rw [show i + (j + t * (R.copies * R.blockLength) - i) =
      j + t * (R.copies * R.blockLength) by omega] at this
    exact this
  exact (route_budget_two_invariant_period R j t).mp hstart

theorem budgetTwoInvariantAt_positive (R : RepeatedColourRoute) (i : Nat)
    (h : BudgetTwoInvariantAt R i) : ComparisonPositive R 2 i := by
  obtain ⟨D, hD, hI⟩ := h
  have := hI.1
  unfold ComparisonPositive
  omega

theorem route_comparison_positive_period (R : RepeatedColourRoute) (c j t : Nat) :
    ComparisonPositive R c (j + t * (R.copies * R.blockLength)) ↔ ComparisonPositive R c j := by
  induction t with
  | zero => simp
  | succ t ih =>
    unfold ComparisonPositive at *
    have e1 : j + (t + 1) * (R.copies * R.blockLength) =
        (j + t * (R.copies * R.blockLength)) + R.copies * R.blockLength := by
      rw [Nat.succ_mul]; omega
    have e2 : (j + t * (R.copies * R.blockLength)) + R.copies * R.blockLength + R.blockLength =
        ((j + t * (R.copies * R.blockLength)) + R.blockLength) + R.copies * R.blockLength := by
      omega
    rw [e1, e2, R.cut_period, R.cut_period, R.gap_period]
    exact ih

/-- If some cut is not positive and some cut is positive, some nonpositive cut is
    immediately followed by a positive cut. -/
theorem route_exists_rise (R : RepeatedColourRoute) (c : Nat)
    (hnp : ∃ i, ¬ ComparisonPositive R c i)
    (hp : ∃ i, ComparisonPositive R c i) :
    ∃ i, ¬ ComparisonPositive R c i ∧ ComparisonPositive R c (i + 1) := by
  obtain ⟨p, hp⟩ := hp
  -- walk backward from p until a nonpositive cut
  have hN : 1 ≤ R.copies * R.blockLength := by
    have := R.copies_ge_two
    have := R.block_nonempty
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  obtain ⟨n, hn⟩ := hnp
  -- consider n shifted forward past p
  obtain ⟨t, ht⟩ : ∃ t, p ≤ n + t * (R.copies * R.blockLength) := by
    refine ⟨p + n, ?_⟩
    have : p + n ≤ (p + n) * (R.copies * R.blockLength) :=
      Nat.le_mul_of_pos_right _ hN
    omega
  let n' := n + t * (R.copies * R.blockLength)
  have hn' : ¬ ComparisonPositive R c n' := by
    intro h
    exact hn ((route_comparison_positive_period R c n t).mp h)
  -- from n' go forward to a copy of p
  obtain ⟨s, hs⟩ : ∃ s, n' ≤ p + s * (R.copies * R.blockLength) := by
    refine ⟨n' + p, ?_⟩
    have : n' + p ≤ (n' + p) * (R.copies * R.blockLength) :=
      Nat.le_mul_of_pos_right _ hN
    omega
  let p' := p + s * (R.copies * R.blockLength)
  have hp' : ComparisonPositive R c p' :=
    (route_comparison_positive_period R c p s).mpr hp
  have hle : n' ≤ p' := hs
  have hex : ∃ d, ComparisonPositive R c (n' + d) := ⟨p' - n', by
    rw [show n' + (p' - n') = p' by omega]
    exact hp'⟩
  -- the first positive cut after n', found by bounded search
  have hsearch : ∀ d, (∃ e, e ≤ d ∧ ComparisonPositive R c (n' + e)) →
      ∃ i, ¬ ComparisonPositive R c i ∧ ComparisonPositive R c (i + 1) := by
    intro d
    induction d with
    | zero =>
      intro ⟨e, he, hpe⟩
      have : e = 0 := by omega
      subst this
      exact absurd hpe hn'
    | succ d ih =>
      intro ⟨e, he, hpe⟩
      by_cases hz : ∃ e', e' ≤ d ∧ ComparisonPositive R c (n' + e')
      · exact ih hz
      · -- no positive in the first d steps, so e = d+1 and the previous is nonpositive
        have heq : e = d + 1 := by
          by_cases hlt : e ≤ d
          · exact absurd ⟨e, hlt, hpe⟩ hz
          · omega
        subst heq
        refine ⟨n' + d, ?_, ?_⟩
        · intro hpprev
          exact hz ⟨d, by omega, hpprev⟩
        · rw [show n' + d + 1 = n' + (d + 1) by omega]
          exact hpe
  obtain ⟨d, hd⟩ := hex
  exact hsearch d ⟨d, by omega, hd⟩


/-- A rise on the route: a nonpositive budget-two comparison followed by a
    positive one puts the next cut in the invariant. -/
theorem route_budget_two_rise (R : RepeatedColourRoute) (i : Nat)
    (hnp : ¬ ComparisonPositive R 2 i)
    (hp : ComparisonPositive R 2 (i + 1)) : BudgetTwoInvariantAt R (i + 1) := by
  unfold ComparisonPositive at hnp hp
  have hfar : i + 1 + R.blockLength = (i + R.blockLength) + 1 := by omega
  rw [hfar] at hp
  have hs1 := R.shoot_step i
  have hs2 := R.shoot_step (i + R.blockLength)
  rw [R.factor_period i] at hs2
  let Dn := plantingIter 2 (R.cut ((i + R.blockLength) + 1)) -
    plantingIter (R.gap (i + 1)) (R.cut (i + 1))
  let E := plantingIter (R.gap i) (R.cut i) -
    plantingIter 2 (R.cut (i + R.blockLength))
  have hE : plantingIter (R.gap i) (R.cut i) =
      plantingIter 2 (R.cut (i + R.blockLength)) + E := by
    show _ = _ + (plantingIter (R.gap i) (R.cut i) -
      plantingIter 2 (R.cut (i + R.blockLength)))
    omega
  have hDn : plantingIter 2 (R.cut ((i + R.blockLength) + 1)) =
      plantingIter (R.gap (i + 1)) (R.cut (i + 1)) + Dn := by
    show _ = _ + (plantingIter 2 (R.cut ((i + R.blockLength) + 1)) -
      plantingIter (R.gap (i + 1)) (R.cut (i + 1)))
    omega
  have hpos : 0 < Dn := by
    show 0 < plantingIter 2 (R.cut ((i + R.blockLength) + 1)) -
      plantingIter (R.gap (i + 1)) (R.cut (i + 1))
    omega
  have hI := budget_two_rise_lands_in_invariant (a := R.factor i)
    (k := R.gap i) (b := R.before i) (h := R.before (i + R.blockLength))
    (j := R.gap (i + 1)) (x := R.cut i) (y := R.cut (i + R.blockLength))
    (u := plantingIter (R.before i) (R.cut i))
    (v := plantingIter (R.before (i + R.blockLength)) (R.cut (i + R.blockLength)))
    (u' := R.cut (i + 1)) (v' := R.cut ((i + R.blockLength) + 1))
    (E := E) (Dn := Dn)
    (R.factor_shoot i) (R.gap_slide i) rfl rfl hs1 hs2 hE hDn hpos
    (R.cut_odd _) (R.cut_odd _) (R.cut_after_shoot _) (R.cut_after_shoot _)
  refine ⟨Dn, ?_, hI⟩
  rw [hfar]
  exact hDn

/-- **Two plantings per copy: every adjusted comparison is an equality.** -/
theorem budget_two_closed_route_all_equal (R : RepeatedColourRoute)
    (hsum : ∀ start, countSum (blockGap R start) R.copies = 2 * R.copies) :
    ∀ i, ComparisonEqual R 2 i := by
  intro i
  have hnpos : ¬ ComparisonPositive R 2 i := by
    intro hpos
    -- mixed or all positive: if some cut is not positive, a rise gives the invariant
    by_cases hmix : ∃ j, ¬ ComparisonPositive R 2 j
    · obtain ⟨r, hr, hr1⟩ := route_exists_rise R 2 hmix ⟨i, hpos⟩
      have hinv := route_budget_two_rise R r hr hr1
      have hall := route_budget_two_invariant_everywhere R (r + 1) hinv
      have hposall : ∀ j, ComparisonPositive R 2 j :=
        fun j => budgetTwoInvariantAt_positive R j (hall j)
      obtain ⟨j, hj⟩ := hmix
      exact hj (hposall j)
    · -- all positive
      have hstep : ∀ t, t < R.copies →
          plantingIter (blockGap R i t) (blockCut R i t) <
            plantingIter 2 (blockCut R i (t + 1)) := by
        intro t _
        have hp : ComparisonPositive R 2 (i + t * R.blockLength) := by
          by_cases h : ComparisonPositive R 2 (i + t * R.blockLength)
          · exact h
          · exact absurd ⟨_, h⟩ hmix
        unfold ComparisonPositive at hp
        unfold blockGap blockCut
        rw [Nat.succ_mul]
        have e : i + (t * R.blockLength + R.blockLength) =
            i + t * R.blockLength + R.blockLength := by omega
        rw [e]
        exact hp
      have hcomb := combine_strict 2 (blockCut R i) (blockGap R i) R.copies hstep (by
        have := R.copies_ge_two; omega)
      rw [hsum i, blockCut_copies] at hcomb
      exact Nat.lt_irrefl _ hcomb
  have hnneg : ¬ ComparisonNegative R 2 i := by
    intro hneg
    have hweak : ∀ j, plantingIter 2 (R.cut (j + R.blockLength)) ≤
        plantingIter (R.gap j) (R.cut j) := by
      intro j
      by_cases hp : ComparisonPositive R 2 j
      · -- a positive cut would make a rise, hence the invariant everywhere
        exfalso
        obtain ⟨r, hr, hr1⟩ := route_exists_rise R 2 ⟨i, hnpos⟩ ⟨j, hp⟩
        have hinv := route_budget_two_rise R r hr hr1
        have hall := route_budget_two_invariant_everywhere R (r + 1) hinv
        exact hnpos (budgetTwoInvariantAt_positive R i (hall i))
      · unfold ComparisonPositive at hp
        omega
    have hstep : ∀ t, t < R.copies →
        plantingIter 2 (blockCut R i (t + 1)) ≤
          plantingIter (blockGap R i t) (blockCut R i t) := by
      intro t _
      have := hweak (i + t * R.blockLength)
      unfold blockGap blockCut
      rw [Nat.succ_mul]
      have e : i + (t * R.blockLength + R.blockLength) =
          i + t * R.blockLength + R.blockLength := by omega
      rw [e]
      exact this
    have hstrict : plantingIter 2 (blockCut R i (0 + 1)) <
        plantingIter (blockGap R i 0) (blockCut R i 0) := by
      unfold ComparisonNegative at hneg
      unfold blockGap blockCut
      rw [Nat.succ_mul, Nat.zero_mul]
      simpa using hneg
    have hcomb := combine_reverse_weak_with_one_strict 2 (blockCut R i) (blockGap R i) R.copies
      hstep 0 (by have := R.copies_ge_two; omega) hstrict
    rw [hsum i, blockCut_copies] at hcomb
    exact Nat.lt_irrefl _ hcomb
  unfold ComparisonEqual ComparisonPositive ComparisonNegative at *
  omega

/-- **Two plantings per copy: every block of one copy holds exactly two plantings,
    and the route returns to the same cut after one copy.** -/
theorem budget_two_closed_route_two_plantings_and_return (R : RepeatedColourRoute)
    (hsum : ∀ start, countSum (blockGap R start) R.copies = 2 * R.copies) :
    ∀ i, R.gap i = 2 ∧ R.cut (i + R.blockLength) = R.cut i := by
  intro i
  have heq := budget_two_closed_route_all_equal R hsum i
  unfold ComparisonEqual at heq
  have h := budget_two_equal_forces_two_plantings (k := R.gap i)
    (x := R.cut i) (y := R.cut (i + R.blockLength))
    (R.cut_odd i) (R.cut_odd _) (R.cut_after_shoot i) (R.cut_after_shoot _) heq
  exact ⟨h.1, h.2.symm⟩

theorem budget_two_closed_route_returns_after_one_copy (R : RepeatedColourRoute)
    (hsum : ∀ start, countSum (blockGap R start) R.copies = 2 * R.copies) (i : Nat) :
    R.cut (i + R.blockLength) = R.cut i :=
  (budget_two_closed_route_two_plantings_and_return R hsum i).2

theorem budget_two_closed_route_block_has_two_plantings (R : RepeatedColourRoute)
    (hsum : ∀ start, countSum (blockGap R start) R.copies = 2 * R.copies) (i : Nat) :
    R.gap i = 2 :=
  (budget_two_closed_route_two_plantings_and_return R hsum i).1

/-! ## More plantings per copy, when every block holds enough plantings -/

/-- The same route with `d` plantings removed from every block count. -/
def reduceBlockCounts (R : RepeatedColourRoute) (d : Nat) (hmin : ∀ i, d ≤ R.gap i) :
    RepeatedColourRoute :=
  { R with
    gap := fun i => R.gap i - d
    gap_period := fun i => by
      show R.gap (i + R.copies * R.blockLength) - d = R.gap i - d
      rw [R.gap_period]
    gap_slide := fun i => by
      show (R.gap (i + 1) - d) + R.before i = (R.gap i - d) + R.before (i + R.blockLength)
      have := R.gap_slide i
      have := hmin i
      have := hmin (i + 1)
      omega }

theorem reduceBlockCounts_copies (R : RepeatedColourRoute) (d : Nat) (hmin : ∀ i, d ≤ R.gap i) :
    (reduceBlockCounts R d hmin).copies = R.copies := rfl

theorem reduceBlockCounts_blockLength (R : RepeatedColourRoute) (d : Nat) (hmin : ∀ i, d ≤ R.gap i) :
    (reduceBlockCounts R d hmin).blockLength = R.blockLength := rfl

theorem reduceBlockCounts_cut (R : RepeatedColourRoute) (d : Nat) (hmin : ∀ i, d ≤ R.gap i) :
    (reduceBlockCounts R d hmin).cut = R.cut := rfl

theorem reduceBlockCounts_gap (R : RepeatedColourRoute) (d i : Nat) (hmin : ∀ i, d ≤ R.gap i) :
    (reduceBlockCounts R d hmin).gap i = R.gap i - d := rfl

/-- Removing the same number of plantings from both sides keeps the adjusted
    comparison: budget `d + 2` against `k` is budget two against `k - d`. -/
theorem plantingIter_reduce_iff (d k x y : Nat) (hk : d ≤ k) :
    (plantingIter k x < plantingIter (d + 2) y ↔
      plantingIter (k - d) x < plantingIter 2 y) ∧
    (plantingIter (d + 2) y < plantingIter k x ↔
      plantingIter 2 y < plantingIter (k - d) x) ∧
    (plantingIter (d + 2) y = plantingIter k x ↔
      plantingIter 2 y = plantingIter (k - d) x) := by
  have e1 : plantingIter k x = plantingIter d (plantingIter (k - d) x) := by
    rw [← plantingIter_add]
    congr 1
    omega
  have e2 : plantingIter (d + 2) y = plantingIter d (plantingIter 2 y) := by
    rw [← plantingIter_add]
  rw [e1, e2]
  exact ⟨plantingIter_lt_iff d _ _, plantingIter_lt_iff d _ _, plantingIter_eq_iff d _ _⟩

theorem countSum_reduce (R : RepeatedColourRoute) (d start : Nat)
    (hmin : ∀ i, d ≤ R.gap i) :
    countSum (blockGap (reduceBlockCounts R d hmin) start) R.copies + d * R.copies =
      countSum (blockGap R start) R.copies := by
  induction R.copies with
  | zero => simp [countSum]
  | succ n ih =>
    rw [countSum_succ, countSum_succ, Nat.mul_succ]
    have hb : blockGap (reduceBlockCounts R d hmin) start n = blockGap R start n - d := rfl
    have hle := hmin (start + n * R.blockLength)
    have hb2 : blockGap R start n = R.gap (start + n * R.blockLength) := rfl
    omega

/-- **Budget `c ≥ 2` with `c * q` plantings, when every block of one copy holds at
    least `c - 2` plantings: every block holds exactly `c` plantings and the route
    returns to the same cut after one copy.** -/
theorem budget_ge_two_closed_route_plantings_and_return (R : RepeatedColourRoute) (c : Nat)
    (hc : 2 ≤ c)
    (hmin : ∀ i, c - 2 ≤ R.gap i)
    (hsum : ∀ start, countSum (blockGap R start) R.copies = c * R.copies) :
    ∀ i, R.gap i = c ∧ R.cut (i + R.blockLength) = R.cut i := by
  intro i
  let d := c - 2
  let S := reduceBlockCounts R d hmin
  have hsumS : ∀ start, countSum (blockGap S start) S.copies = 2 * S.copies := by
    intro start
    have h := countSum_reduce R d start hmin
    have hs := hsum start
    have hc' : c * R.copies = d * R.copies + 2 * R.copies := by
      have : c = d + 2 := by omega
      rw [this, Nat.add_mul]
    show countSum (blockGap (reduceBlockCounts R d hmin) start) R.copies = 2 * R.copies
    omega
  have h := budget_two_closed_route_two_plantings_and_return S hsumS i
  have hg : S.gap i = R.gap i - d := rfl
  have hcut : S.cut = R.cut := rfl
  have hbl : S.blockLength = R.blockLength := rfl
  rw [hg, hcut, hbl] at h
  have hle := hmin i
  exact ⟨by omega, h.2⟩
end LeanStructural
