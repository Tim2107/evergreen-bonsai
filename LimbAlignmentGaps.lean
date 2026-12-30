import MatchingPathGaps

/-!
# LimbAlignmentGaps

The gap at any cut inside a shared stretch of moves.
The moves already taken put powers of two into the gap, and the shoots
still ahead put powers of three into it.
-/

namespace LeanStructural

/-- Every move lands on an odd node. -/
theorem move_output_odd {m : PathMove} {x z : Nat} (h : MoveStep m x z) : z % 2 = 1 := by
  cases m with
  | shortShoot =>
    simp only [MoveStep] at h
    omega
  | longShoot =>
    simp only [MoveStep] at h
    omega
  | planting =>
    simp only [MoveStep] at h
    omega

/-- The node reached after a nonempty shared stretch is odd. -/
theorem sameMoves_output_odd {m : PathMove} {rest : List PathMove} {x y x' y' : Nat}
    (h : SameMoves (m :: rest) x y x' y') : x' % 2 = 1 ∧ y' % 2 = 1 := by
  induction rest generalizing m x y with
  | nil =>
    cases h with
    | cons hx hy hnil =>
      cases hnil
      exact ⟨move_output_odd hx, move_output_odd hy⟩
  | cons n rest ih =>
    cases h with
    | cons hx hy hrest =>
      exact ih hrest

/-- Splitting a shared stretch at a cut. -/
theorem sameMoves_append_split {before after : List PathMove} {x y x' y' : Nat}
    (h : SameMoves (before ++ after) x y x' y') :
    ∃ x1 y1, SameMoves before x y x1 y1 ∧ SameMoves after x1 y1 x' y' := by
  induction before generalizing x y with
  | nil =>
    exact ⟨x, y, SameMoves.nil x y, h⟩
  | cons m rest ih =>
    cases h with
    | cons hx hy hrest =>
      obtain ⟨x1, y1, hb, ha⟩ := ih hrest
      exact ⟨x1, y1, SameMoves.cons hx hy hb, ha⟩

theorem shootTotal_append (a b : List PathMove) :
    shootTotal (a ++ b) = shootTotal a + shootTotal b := by
  induction a with
  | nil => simp [shootTotal]
  | cons m rest ih =>
    simp only [List.cons_append, shootTotal, ih]
    omega

theorem shootWeight_le_doublingWeight (m : PathMove) : shootWeight m ≤ doublingWeight m := by
  cases m <;> simp [shootWeight, doublingWeight]

theorem shootTotal_le_doublingTotal (moves : List PathMove) :
    shootTotal moves ≤ doublingTotal moves := by
  induction moves with
  | nil => simp [shootTotal, doublingTotal]
  | cons m rest ih =>
    have := shootWeight_le_doublingWeight m
    simp only [shootTotal, doublingTotal]
    omega

theorem two_pow_le_three_pow_align (s : Nat) : 2 ^ s ≤ 3 ^ s :=
  Nat.pow_le_pow_left (by decide) s

/-- **The gap at any cut.**
If two paths share the moves `before` up to a cut and the moves `after` beyond it,
and both starting nodes are odd, then the gap at the cut is divisible by
`2^(1 + D)` and by `3^s`, where `D` counts the doublings already taken and
`s` counts the shoots still ahead. Plantings count as doublings, not as shoots. -/
theorem joint_gap_at_cut {before after : List PathMove} {x y xc yc x' y' : Nat}
    (hle : x ≤ y) (hxodd : x % 2 = 1) (hyodd : y % 2 = 1)
    (hb : SameMoves before x y xc yc) (ha : SameMoves after xc yc x' y') :
    xc ≤ yc ∧ 2 ^ (doublingTotal before + 1) ∣ yc - xc ∧ 3 ^ shootTotal after ∣ yc - xc := by
  obtain ⟨hord, _⟩ := sameMoves_gap hle hb
  obtain ⟨_, _, htwo⟩ := sameMoves_gap_divisibility hle hxodd hyodd hb
  refine ⟨hord, htwo, ?_⟩
  -- the nodes at the cut are odd
  have hodd : xc % 2 = 1 ∧ yc % 2 = 1 := by
    cases before with
    | nil =>
      cases hb
      exact ⟨hxodd, hyodd⟩
    | cons m rest =>
      exact sameMoves_output_odd hb
  obtain ⟨_, hthree, _⟩ := sameMoves_gap_divisibility hord hodd.1 hodd.2 ha
  exact hthree

/-- The two factors together divide the gap at the cut. -/ 
theorem joint_gap_product {before after : List PathMove} {x y xc yc x' y' : Nat}
    (hle : x ≤ y) (hxodd : x % 2 = 1) (hyodd : y % 2 = 1)
    (hb : SameMoves before x y xc yc) (ha : SameMoves after xc yc x' y') :
    2 ^ (doublingTotal before + 1) * 3 ^ shootTotal after ∣ yc - xc := by
  obtain ⟨_, htwo, hthree⟩ := joint_gap_at_cut hle hxodd hyodd hb ha
  have hcop : Nat.Coprime (2 ^ (doublingTotal before + 1)) (3 ^ shootTotal after) :=
    Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 3)
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop htwo hthree

/-- A positive gap at the cut is at least `2^(1+D) * 3^s`. -/ 
theorem joint_gap_lower {before after : List PathMove} {x y xc yc x' y' : Nat}
    (hlt : x < y) (hxodd : x % 2 = 1) (hyodd : y % 2 = 1)
    (hb : SameMoves before x y xc yc) (ha : SameMoves after xc yc x' y') :
    2 ^ (doublingTotal before + 1) * 3 ^ shootTotal after ≤ yc - xc := by
  have hlt' : xc < yc := by
    have h1 := sameMoves_preserves_order hlt hb
    -- order is preserved by the prefix; the suffix is not needed
    exact h1
  have hdvd := joint_gap_product (Nat.le_of_lt hlt) hxodd hyodd hb ha
  exact Nat.le_of_dvd (by omega) hdvd

/-- **A shared stretch of `s` shoots forces a gap of at least `2^(1+s)` at every cut.**
Each shoot contributes at least one doubling before the cut or one shoot after it. -/
theorem joint_gap_two_pow {before after : List PathMove} {x y xc yc x' y' : Nat}
    (hlt : x < y) (hxodd : x % 2 = 1) (hyodd : y % 2 = 1)
    (hb : SameMoves before x y xc yc) (ha : SameMoves after xc yc x' y') :
    2 ^ (shootTotal (before ++ after) + 1) ≤ yc - xc := by
  have hlow := joint_gap_lower hlt hxodd hyodd hb ha
  have hD := shootTotal_le_doublingTotal before
  have hcount : shootTotal (before ++ after) ≤ doublingTotal before + shootTotal after := by
    rw [shootTotal_append]
    omega
  have h3 := two_pow_le_three_pow_align (shootTotal after)
  calc
    2 ^ (shootTotal (before ++ after) + 1)
        ≤ 2 ^ (doublingTotal before + shootTotal after + 1) :=
          Nat.pow_le_pow_right (by decide) (by omega)
    _ = 2 ^ (doublingTotal before + 1) * 2 ^ shootTotal after := by
          rw [← Nat.pow_add]
          congr 1
          omega
    _ ≤ 2 ^ (doublingTotal before + 1) * 3 ^ shootTotal after :=
          Nat.mul_le_mul_left _ h3
    _ ≤ yc - xc := hlow

/-- A shared stretch of 89 shoots forces a gap of at least `2^90` at every cut. -/
theorem joint_gap_89 {before after : List PathMove} {x y xc yc x' y' : Nat}
    (hlt : x < y) (hxodd : x % 2 = 1) (hyodd : y % 2 = 1)
    (hb : SameMoves before x y xc yc) (ha : SameMoves after xc yc x' y')
    (hs : 89 ≤ shootTotal (before ++ after)) :
    2 ^ 90 ≤ yc - xc := by
  have h := joint_gap_two_pow hlt hxodd hyodd hb ha
  have : 2 ^ 90 ≤ 2 ^ (shootTotal (before ++ after) + 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- The worked cuts of two greens followed by two reds, from 91 and 253. -/
theorem joint_example_91_253 :
    3 * 121 + 1 = 4 * 91 ∧ 3 * 161 + 1 = 4 * 121 ∧ 3 * 107 + 1 = 2 * 161 ∧ 3 * 71 + 1 = 2 * 107 ∧
    3 * 337 + 1 = 4 * 253 ∧ 3 * 449 + 1 = 4 * 337 ∧ 3 * 299 + 1 = 2 * 449 ∧ 3 * 199 + 1 = 2 * 299 ∧
    253 - 91 = 2 ^ 1 * 3 ^ 4 ∧ 337 - 121 = 2 ^ 3 * 3 ^ 3 ∧ 449 - 161 = 2 ^ 5 * 3 ^ 2 ∧
    299 - 107 = 2 ^ 6 * 3 ^ 1 ∧ 199 - 71 = 2 ^ 7 := by
  decide

/-- The crest axils 161 and 449: four doublings from the two incoming greens,
one extra factor of two from oddness, and two threes for the outgoing reds. -/
theorem joint_example_crest :
    449 - 161 = 2 ^ (1 + 2 * 2) * 3 ^ 2 := by
  decide

/-- Move totals of the family with 400,000,001 differing columns. -/
theorem family_totals :
    let blocks := 400000001
    let longer := 28715906
    let extra := 75447753
    let green := 2 * (52 * blocks + extra) + blocks
    let red := 2 * (37 * blocks + longer - extra) + blocks - 1
    green = 42150895611 ∧ red = 29906536380 ∧ green + red = 72057431991 ∧
    2 * green + red + 2 = 114208327604 ∧
    2 * (90 * blocks + longer) = green + red + 1 ∧
    Nat.gcd (2 * green + red + 2) (green + red) = 1 := by
  decide

/-- The earlier running score of that family, and the deletion bound. -/
theorem family_score :
    10 * 29906536380 - 7 * 42150895611 - 34 = 4009094489 ∧
    4009094489 - 10 * 161 = 4009092879 ∧
    17 * (2 * 161) < 4009092879 := by
  decide

/-- One stretch of the coded family: `52 + u` greens and `37 + v - u` reds,
and length `89 + v`. -/
theorem family_block_counts (u v : Nat) (hu : u ≤ 1) (hv : v ≤ 1) :
    1 + 10 + 29 + 6 + (6 + u) = 52 + u ∧
    1 + 1 + 29 + 1 + (5 + v - u) = 37 + v - u ∧
    (52 + u) + (37 + v - u) = 89 + v := by
  omega

end LeanStructural
