import RepeatedShootColoursAcrossLimbs

/-!
# JointPassageOrder

Pure Nat formalization (0 sorry, standard axioms only).

Two kinds of joint, read in the direction from seed to vine:

* a red-to-green joint, where a short shoot arrives and a long shoot leaves;
* a green-to-red joint, where a long shoot arrives and a short shoot leaves.

A red-to-green passage is the short shoot into the joint followed by the long
shoot out of it. A green-to-red passage is the long shoot into the joint
followed by the short shoot out of it.

* A red-to-green passage sends `x` to `(8 * x - 7) / 9`.
* A green-to-red passage sends `y` to `(8 * y - 5) / 9`.
* Comparing a red-to-green passage with a green-to-red passage, the signed
  difference after the passage is `(8 * difference_before - 2) / 9`.
  For distinct odd starting nodes the sign survives and the difference after
  the passage has exactly one factor of two.
* A red-to-green joint is below both neighbours; a green-to-red joint is above
  both neighbours.
* Two shoot sequences are swap-matched when they are built from identical
  single shoots and from exchanged pairs, red-green against green-red.
  Swap-matched sequences keep the order of their starting nodes, and so does
  planting.
* If the seeds of a closed walk of plantings have pairwise swap-matched shoot
  sequences from seed to bearer, all seeds are equal.
-/

namespace LeanStructural

/-! ## The example `47 → 31 → 41 → 27` -/

theorem joint_example_nodes :
    shortShoot 47 = some 31 ∧ longShoot 31 = some 41 ∧ shortShoot 41 = some 27 ∧ isVine 27 := by
  unfold isVine; decide

/-- `31` is a red-to-green joint and the collar: it takes the long shoot, and the
    next node `41` takes the short shoot into the vine. -/
theorem joint_example_collar :
    isLongShootSource 31 ∧ longShootRaw 31 = 41 ∧ shortShootRaw 41 = 27 ∧ isVine 27 := by
  unfold isVine isLongShootSource; decide

/-- `41` is a green-to-red joint. -/
theorem joint_example_green_to_red_joint :
    isLongShootSource 31 ∧ longShootRaw 31 = 41 ∧ isShortShootSource 41 := by
  unfold isLongShootSource isShortShootSource; decide

theorem joint_example_differences :
    47 - 31 = 16 ∧ 41 - 31 = 10 ∧ 41 - 27 = 14 := by
  decide

/-! ## Passage formulas -/

/-- A red-to-green passage: short shoot from `x` to `m`, long shoot from `m` to `z`. -/
def RedToGreenPassage (x z : Nat) : Prop :=
  ∃ m, 3 * m + 1 = 2 * x ∧ 3 * z + 1 = 4 * m

/-- A green-to-red passage: long shoot from `y` to `m`, short shoot from `m` to `z`. -/
def GreenToRedPassage (y z : Nat) : Prop :=
  ∃ m, 3 * m + 1 = 4 * y ∧ 3 * z + 1 = 2 * m

theorem red_to_green_passage_formula {x z : Nat} (h : RedToGreenPassage x z) :
    9 * z + 7 = 8 * x := by
  obtain ⟨m, hm, hz⟩ := h
  omega

theorem green_to_red_passage_formula {y z : Nat} (h : GreenToRedPassage y z) :
    9 * z + 5 = 8 * y := by
  obtain ⟨m, hm, hz⟩ := h
  omega

/-! ## Comparing the two passages -/

/-- Red-to-green passage against green-to-red passage, first start larger:
    `9 * (z - w) + 2 = 8 * (x - y)`. -/
theorem passage_difference_of_larger_red_to_green {x y z w : Nat}
    (hx : RedToGreenPassage x z) (hy : GreenToRedPassage y w) (hxy : y < x) :
    w < z ∧ 9 * (z - w) + 2 = 8 * (x - y) := by
  have h1 := red_to_green_passage_formula hx
  have h2 := green_to_red_passage_formula hy
  omega

/-- Red-to-green passage against green-to-red passage, second start larger:
    `9 * (w - z) = 8 * (y - x) + 2`. -/
theorem passage_difference_of_larger_green_to_red {x y z w : Nat}
    (hx : RedToGreenPassage x z) (hy : GreenToRedPassage y w) (hyx : x < y) :
    z < w ∧ 9 * (w - z) = 8 * (y - x) + 2 := by
  have h1 := red_to_green_passage_formula hx
  have h2 := green_to_red_passage_formula hy
  omega

/-- The sign of the difference survives the complete passage. -/
theorem passage_keeps_order {x y z w : Nat}
    (hx : RedToGreenPassage x z) (hy : GreenToRedPassage y w) :
    (x < y ↔ z < w) ∧ (y < x ↔ w < z) ∧ (x = y ↔ z = w) := by
  have h1 := red_to_green_passage_formula hx
  have h2 := green_to_red_passage_formula hy
  omega

/-- The difference after the passage has exactly one factor of two:
    it is even and not divisible by four. Needs odd starting nodes. -/
theorem passage_difference_exactly_one_factor_two {x y z w : Nat}
    (hx : RedToGreenPassage x z) (hy : GreenToRedPassage y w)
    (hxo : x % 2 = 1) (hyo : y % 2 = 1) :
    (w < z → (z - w) % 2 = 0 ∧ (z - w) % 4 ≠ 0) ∧
    (z < w → (w - z) % 2 = 0 ∧ (w - z) % 4 ≠ 0) := by
  have h1 := red_to_green_passage_formula hx
  have h2 := green_to_red_passage_formula hy
  constructor
  · intro hwz
    constructor <;> omega
  · intro hzw
    constructor <;> omega

/-! ## Joints and their neighbours -/

/-- A red-to-green joint lies below the node before it and below the node after it. -/
theorem red_to_green_joint_below_neighbours {p j n : Nat}
    (hp : 3 * j + 1 = 2 * p) (hn : 3 * n + 1 = 4 * j) (hj : 1 < j) :
    j < p ∧ j < n := by
  omega

/-- A green-to-red joint lies above the node before it and above the node after it. -/
theorem green_to_red_joint_above_neighbours {p j n : Nat}
    (hp : 3 * j + 1 = 4 * p) (hn : 3 * n + 1 = 2 * j) (hpo : p % 2 = 1) :
    p < j ∧ n < j := by
  omega

/-! ## Swap-matched shoot sequences -/



/-- Following a shoot sequence from `x` reaches `z`. -/
inductive FollowsShoots : List Nat → Nat → Nat → Prop
  | done (x : Nat) : FollowsShoots [] x x
  | step {a : Nat} {rest : List Nat} {x m z : Nat} :
      (a = 2 ∨ a = 4) → 3 * m + 1 = a * x → FollowsShoots rest m z →
      FollowsShoots (a :: rest) x z

/-- Two shoot sequences are swap-matched when they are built from identical
    single shoots and from exchanged pairs, red-green against green-red. -/
inductive SwapMatched : List Nat → List Nat → Prop
  | nil : SwapMatched [] []
  | same {a : Nat} {u v : List Nat} : (a = 2 ∨ a = 4) → SwapMatched u v →
      SwapMatched (a :: u) (a :: v)
  | redGreen_greenRed {u v : List Nat} : SwapMatched u v →
      SwapMatched (2 :: 4 :: u) (4 :: 2 :: v)
  | greenRed_redGreen {u v : List Nat} : SwapMatched u v →
      SwapMatched (4 :: 2 :: u) (2 :: 4 :: v)

theorem odd_after_shoot_equation {a x m : Nat} (ha : a = 2 ∨ a = 4) (hx : x % 2 = 1)
    (hm : 3 * m + 1 = a * x) : m % 2 = 1 := by
  have h1 := Nat.div_add_mod x 2
  have h2 := Nat.div_add_mod m 2
  rcases ha with rfl | rfl <;> omega

/-- One identical shoot keeps the order of two nodes. -/
theorem same_shoot_keeps_order {a x y x' y' : Nat} (ha : a = 2 ∨ a = 4)
    (hx : 3 * x' + 1 = a * x) (hy : 3 * y' + 1 = a * y) :
    (x < y ↔ x' < y') ∧ (y < x ↔ y' < x') ∧ (x = y ↔ x' = y') := by
  rcases ha with rfl | rfl <;> omega

/-- Swap-matched shoot sequences keep the order of their odd starting nodes. -/
theorem swap_matched_keeps_order {u v : List Nat} (hm : SwapMatched u v) :
    ∀ {x y a b : Nat}, x % 2 = 1 → y % 2 = 1 →
      FollowsShoots u x a → FollowsShoots v y b →
      (x < y ↔ a < b) ∧ (y < x ↔ b < a) ∧ (x = y ↔ a = b) := by
  induction hm with
  | nil =>
    intro x y a b _ _ hu hv
    cases hu; cases hv
    exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
  | @same a u v ha h ih =>
    intro x y p q hx hy hu hv
    cases hu with
    | @step a1 rest1 x m p1 ha1 hmx hrest =>
      cases hv with
      | @step a2 rest2 y m2 q1 ha2 hmy hrest' =>
        have hmo : m % 2 = 1 := odd_after_shoot_equation ha1 hx hmx
        have hm2o : m2 % 2 = 1 := odd_after_shoot_equation ha2 hy hmy
        have h1 := same_shoot_keeps_order ha1 hmx hmy
        have h2 := ih hmo hm2o hrest hrest'
        exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩
  | redGreen_greenRed h ih =>
    intro x y p q hx hy hu hv
    cases hu with
    | step ha1 hmx hrest =>
      cases hrest with
      | step ha2 hmz hrest2 =>
        cases hv with
        | step hb1 hmy hrest' =>
          cases hrest' with
          | step hb2 hmw hrest2' =>
            have hpx : RedToGreenPassage x _ := ⟨_, hmx, hmz⟩
            have hpy : GreenToRedPassage y _ := ⟨_, hmy, hmw⟩
            have h1 := passage_keeps_order hpx hpy
            have hzo : _ % 2 = 1 := odd_after_shoot_equation ha2 (odd_after_shoot_equation ha1 hx hmx) hmz
            have hwo : _ % 2 = 1 := odd_after_shoot_equation hb2 (odd_after_shoot_equation hb1 hy hmy) hmw
            have h2 := ih hzo hwo hrest2 hrest2'
            exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩
  | greenRed_redGreen h ih =>
    intro x y p q hx hy hu hv
    cases hu with
    | step ha1 hmx hrest =>
      cases hrest with
      | step ha2 hmz hrest2 =>
        cases hv with
        | step hb1 hmy hrest' =>
          cases hrest' with
          | step hb2 hmw hrest2' =>
            have hpx : GreenToRedPassage x _ := ⟨_, hmx, hmz⟩
            have hpy : RedToGreenPassage y _ := ⟨_, hmy, hmw⟩
            have h1 := passage_keeps_order hpy hpx
            have hzo : _ % 2 = 1 := odd_after_shoot_equation ha2 (odd_after_shoot_equation ha1 hx hmx) hmz
            have hwo : _ % 2 = 1 := odd_after_shoot_equation hb2 (odd_after_shoot_equation hb1 hy hmy) hmw
            have h2 := ih hzo hwo hrest2 hrest2'
            have e1 := red_to_green_passage_formula hpy
            have e2 := green_to_red_passage_formula hpx
            have h2 := ih hzo hwo hrest2 hrest2'
            constructor
            · constructor
              · intro h; exact h2.1.mp (by omega)
              · intro h
                have : _ < _ := h2.1.mpr h
                omega
            constructor
            · constructor
              · intro h; exact h2.2.1.mp (by omega)
              · intro h
                have : _ < _ := h2.2.1.mpr h
                omega
            constructor
            · intro h; exact h2.2.2.mp (by omega)
            · intro h
              have : _ = _ := h2.2.2.mpr h
              omega

/-- Planting keeps order. -/
theorem planting_keeps_order (x y : Nat) :
    (x < y ↔ sprout x < sprout y) ∧ (x = y ↔ sprout x = sprout y) := by
  unfold sprout
  omega

/-! ## Closed walks whose seeds have swap-matched shoot sequences -/

/-- Along a closed walk, the order between each seed and the next seed stays the same. -/
theorem closed_walk_consecutive_order_constant
    (seed bearer : Nat → Nat) (word : Nat → List Nat)
    (hseed_odd : ∀ i, seed i % 2 = 1)
    (hfollow : ∀ i, FollowsShoots (word i) (seed i) (bearer i))
    (hplant : ∀ i, seed (i + 1) = sprout (bearer i))
    (hmatch : ∀ i, SwapMatched (word i) (word (i + 1))) :
    ∀ i,
      (seed 0 < seed 1 ↔ seed i < seed (i + 1)) ∧
      (seed 1 < seed 0 ↔ seed (i + 1) < seed i) ∧
      (seed 0 = seed 1 ↔ seed i = seed (i + 1)) := by
  intro i
  induction i with
  | zero => exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
  | succ i ih =>
    have hord := swap_matched_keeps_order (hmatch i) (hseed_odd i) (hseed_odd (i + 1))
      (hfollow i) (hfollow (i + 1))
    have hp := planting_keeps_order (bearer i) (bearer (i + 1))
    rw [← hplant i, ← hplant (i + 1)] at hp
    have hprev := (planting_keeps_order (bearer (i + 1)) (bearer i)).1
    rw [← hplant i, ← hplant (i + 1)] at hprev
    have e : i + 1 + 1 = i + 2 := by omega
    rw [e]
    exact ⟨ih.1.trans (hord.1.trans hp.1), ih.2.1.trans (hord.2.1.trans hprev), ih.2.2.trans (hord.2.2.trans hp.2)⟩

theorem lt_of_chain_increase (seed : Nat → Nat) (n : Nat)
    (h : ∀ i, i < n → seed i < seed (i + 1)) (hn : 1 ≤ n) : seed 0 < seed n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => exact h 0 (by omega)
    | succ n =>
      have h1 : seed 0 < seed (n + 1) := ih (fun i hi => h i (by omega)) (by omega)
      have h2 : seed (n + 1) < seed (n + 2) := h (n + 1) (by omega)
      exact Nat.lt_trans h1 h2

theorem gt_of_chain_decrease (seed : Nat → Nat) (n : Nat)
    (h : ∀ i, i < n → seed (i + 1) < seed i) (hn : 1 ≤ n) : seed n < seed 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => exact h 0 (by omega)
    | succ n =>
      have h1 : seed (n + 1) < seed 0 := ih (fun i hi => h i (by omega)) (by omega)
      have h2 : seed (n + 2) < seed (n + 1) := h (n + 1) (by omega)
      exact Nat.lt_trans h2 h1

/-- **Closed walk with swap-matched seed-to-bearer shoot sequences: all seeds are equal.**
    `hclose` says the walk returns to its first seed after `q` plantings. -/
theorem closed_walk_swap_matched_all_seeds_equal
    (q : Nat) (hq : 1 ≤ q) (seed bearer : Nat → Nat) (word : Nat → List Nat)
    (hseed_odd : ∀ i, seed i % 2 = 1)
    (hfollow : ∀ i, FollowsShoots (word i) (seed i) (bearer i))
    (hplant : ∀ i, seed (i + 1) = sprout (bearer i))
    (hmatch : ∀ i, SwapMatched (word i) (word (i + 1)))
    (hclose : seed q = seed 0) :
    ∀ i, seed i = seed 0 := by
  have hconst := closed_walk_consecutive_order_constant seed bearer word
    hseed_odd hfollow hplant hmatch
  have heq01 : seed 0 = seed 1 := by
    by_cases hlt : seed 0 < seed 1
    · exfalso
      have hall : ∀ i, i < q → seed i < seed (i + 1) := fun i _ => (hconst i).1.mp hlt
      have := lt_of_chain_increase seed q hall hq
      omega
    · by_cases hgt : seed 1 < seed 0
      · exfalso
        have hall : ∀ i, i < q → seed (i + 1) < seed i := fun i _ => (hconst i).2.1.mp hgt
        have := gt_of_chain_decrease seed q hall hq
        omega
      · omega
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    have : seed i = seed (i + 1) := (hconst i).2.2.mp heq01
    omega

end LeanStructural
