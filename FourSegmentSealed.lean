import ThreeSegmentSealed

/-!
# FourSegmentSealed: Four-Segment Green-Start Stand `G_a R_b G_c R_d`

Pure `Nat` formalization in Goldie's botanical naming (`0 sorry`, standard axioms only).

The four-segment green-start word is `a` long shoots (green), `b` short shoots (red),
`c` long shoots (green), `d` short shoots (red): `fourSegWord a b c d`.

The published input is the set of bounds of
Simons and de Weger for nontrivial positive closed returns, passed as the explicit hypothesis
`SimonsDeWegerBounds` rather than declared as an axiom.
-/

namespace LeanStructural

/-! ## Part 1: Four-segment green-start word and universal exact walk identities -/

/-- Four-segment green-start limb word `G_a R_b G_c R_d`. -/
def fourSegWord (a b c d : Nat) : LimbWord :=
  List.replicate a SegmentStep.longStep ++ List.replicate b SegmentStep.shortStep ++
    List.replicate c SegmentStep.longStep ++ List.replicate d SegmentStep.shortStep

/-- Positive constant on the Created Seed side of the Created Seed identity. -/
def fourSegConstPos (a b c d : Nat) : Nat :=
  2 ^ (2 * a + b + 2 * c + d + 2) + 2 ^ (2 * c + d + 3) * 3 ^ (a + b) + 3 ^ (a + b + c + d + 1)

/-- Constant on the Starting Seed side of the Created Seed identity. -/
def fourSegConstNeg (a b c d : Nat) : Nat :=
  2 ^ (b + 2 * c + d + 3) * 3 ^ a + 2 ^ (d + 3) * 3 ^ (a + b + c)

/-- Slope of the Distance line of the four-segment green-start stand (outgrowing columns). -/
def fourSegSlope (a b c d : Nat) : Nat :=
  2 ^ (2 * a + b + 2 * c + d + 2) - 3 ^ (a + b + c + d)

/-- Balance Point numerator `fourSegConstPos - fourSegConstNeg` (the Balance Point is this
numerator divided by the slope). -/
def fourSegBalanceNum (a b c d : Nat) : Nat :=
  fourSegConstPos a b c d - fourSegConstNeg a b c d

theorem fourSegWord_length (a b c d : Nat) : (fourSegWord a b c d).length = a + b + c + d := by
  simp [fourSegWord, List.length_append, List.length_replicate]
  omega

theorem fourSegWord_totalDoublings (a b c d : Nat) :
    totalDoublings (fourSegWord a b c d) = 2 * a + b + 2 * c + d := by
  simp only [fourSegWord, totalDoublings_append, totalDoublings_replicate_long,
    totalDoublings_replicate_short]

theorem fourSegWord_take_length (a b c d : Nat) :
    (fourSegWord a b c d).take (a + b + c + d) = fourSegWord a b c d := by
  rw [← fourSegWord_length a b c d]
  exact List.take_length

theorem fourSegWord_ne_nil (a b c d : Nat) (ha : a ≥ 1) : fourSegWord a b c d ≠ [] := by
  intro h
  have hLen := fourSegWord_length a b c d
  rw [h] at hLen
  simp at hLen
  omega

/-- Splitting a successful four-segment walk into its four runs. -/
theorem fourSeg_walk_split (a b c d seed bearer : Nat)
    (hWalk : followWord (fourSegWord a b c d) seed = some bearer) :
    ∃ u v w,
      followWord (List.replicate a SegmentStep.longStep) seed = some u ∧
      followWord (List.replicate b SegmentStep.shortStep) u = some v ∧
      followWord (List.replicate c SegmentStep.longStep) v = some w ∧
      followWord (List.replicate d SegmentStep.shortStep) w = some bearer := by
  unfold fourSegWord at hWalk
  rw [List.append_assoc, List.append_assoc] at hWalk
  obtain ⟨u, hu, hRest1⟩ := followWord_append_split hWalk
  obtain ⟨v, hv, hRest2⟩ := followWord_append_split hRest1
  obtain ⟨w, hw, hd⟩ := followWord_append_split hRest2
  exact ⟨u, v, w, hu, hv, hw, hd⟩

/-- The walk from the Starting Seed to the node after the second green run is a
three-segment green-start walk. -/
theorem fourSeg_prefix_threeSeg (a b c seed w : Nat)
    (hu : ∃ u v,
      followWord (List.replicate a SegmentStep.longStep) seed = some u ∧
      followWord (List.replicate b SegmentStep.shortStep) u = some v ∧
      followWord (List.replicate c SegmentStep.longStep) v = some w) :
    followWord (threeSegWord a b c) seed = some w := by
  obtain ⟨u, v, h1, h2, h3⟩ := hu
  unfold threeSegWord
  rw [followWord_append, followWord_append]
  rw [h1]
  simp only [Option.bind_some]
  rw [h2]
  simp only [Option.bind_some]
  exact h3

/-- **Universal four-segment Bearer identity** (all `a, b, c, d`):
`3^L * bearer + 3^L + 2^(2c+d+1) * 3^(a+b) + 2^D
   = 2^D * seed + 2^(b+2c+d+1) * 3^a + 2^(d+1) * 3^(a+b+c)`,
with `L = a+b+c+d` and `D = 2a+b+2c+d`. -/
theorem fourSeg_bearer_identity (a b c d seed bearer : Nat)
    (hWalk : followWord (fourSegWord a b c d) seed = some bearer) :
    3 ^ (a + b + c + d) * bearer + 3 ^ (a + b + c + d) + 2 ^ (2 * c + d + 1) * 3 ^ (a + b)
        + 2 ^ (2 * a + b + 2 * c + d)
      = 2 ^ (2 * a + b + 2 * c + d) * seed + 2 ^ (b + 2 * c + d + 1) * 3 ^ a
        + 2 ^ (d + 1) * 3 ^ (a + b + c) := by
  obtain ⟨u, v, w, hu, hv, hw, hd⟩ := fourSeg_walk_split a b c d seed bearer hWalk
  have hThree : followWord (threeSegWord a b c) seed = some w :=
    fourSeg_prefix_threeSeg a b c seed w ⟨u, v, hu, hv, hw⟩
  have hW := threeSeg_bearer_identity a b c seed w hThree
  have hR := redRun_identity d w bearer hd
  -- multiply the three-segment identity by `2^d` and the red run identity by `3^(a+b+c)`
  have m1 := congrArg (fun x => 2 ^ d * x) hW
  have m2 := congrArg (fun x => 3 ^ (a + b + c) * x) hR
  simp only [Nat.mul_add] at m1 m2
  -- power bookkeeping
  have eD : 2 ^ (2 * a + b + 2 * c + d) = 2 ^ d * 2 ^ (2 * a + b + 2 * c) := by
    rw [← Nat.pow_add]; congr 1; omega
  have eC : 2 ^ (2 * c + d + 1) = 2 ^ d * 2 ^ (2 * c + 1) := by
    rw [← Nat.pow_add]; congr 1; omega
  have eB : 2 ^ (b + 2 * c + d + 1) = 2 ^ d * 2 ^ (b + 2 * c + 1) := by
    rw [← Nat.pow_add]; congr 1; omega
  have e1 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; ac_rfl
  have qL : 3 ^ (a + b + c + d) = 3 ^ (a + b + c) * 3 ^ d := Nat.pow_add 3 (a + b + c) d
  rw [eD, eC, eB, e1, qL]
  -- normalize products
  have n1 : 3 ^ (a + b + c) * 3 ^ d * bearer = 3 ^ (a + b + c) * (3 ^ d * bearer) := by ac_rfl
  have n2 : 3 ^ (a + b + c) * 3 ^ d = 3 ^ (a + b + c) * 3 ^ d := rfl
  have n3 : 2 ^ d * (3 ^ (a + b + c) * w) = 3 ^ (a + b + c) * (2 ^ d * w) := by ac_rfl
  have n4 : 2 * 2 ^ d * 3 ^ (a + b + c) = 2 * (2 ^ d * 3 ^ (a + b + c)) := by ac_rfl
  rw [n1]
  rw [n4]
  -- from m2: 3^(a+b+c) * (3^d * bearer) + 3^(a+b+c) * 3^d = 3^(a+b+c) * (2^d * w) + 3^(a+b+c) * 2^d
  -- m1 contains 2^d * (3^(a+b+c) * w)
  rw [n3] at m1
  have n5 : 3 ^ (a + b + c) * 2 ^ d = 2 ^ d * 3 ^ (a + b + c) := Nat.mul_comm _ _
  rw [n5] at m2
  simp only [← Nat.mul_assoc] at m1
  have n6 : 3 ^ (a + b + c) * (2 ^ d * w) = 3 ^ (a + b + c) * 2 ^ d * w := by ac_rfl
  have n7 : 2 ^ d * 3 ^ (a + b + c) = 3 ^ (a + b + c) * 2 ^ d := Nat.mul_comm _ _
  omega

/-- **Universal four-segment Created Seed identity** (all `a, b, c, d`):
`3^L * sprout bearer + fourSegConstPos a b c d = 2^(D+2) * seed + fourSegConstNeg a b c d`. -/
theorem fourSeg_createdSeed_identity (a b c d seed bearer : Nat)
    (hWalk : followWord (fourSegWord a b c d) seed = some bearer) :
    3 ^ (a + b + c + d) * sprout bearer + fourSegConstPos a b c d
      = 2 ^ (2 * a + b + 2 * c + d + 2) * seed + fourSegConstNeg a b c d := by
  have hB := fourSeg_bearer_identity a b c d seed bearer hWalk
  have h4 := congrArg (fun x => 4 * x) hB
  simp only [Nat.mul_add] at h4
  have p1 : 2 ^ (2 * a + b + 2 * c + d + 2) = 4 * 2 ^ (2 * a + b + 2 * c + d) := by
    rw [show 2 * a + b + 2 * c + d + 2 = (2 * a + b + 2 * c + d) + 2 by omega, Nat.pow_add]
    omega
  have p2 : 2 ^ (2 * c + d + 3) = 4 * 2 ^ (2 * c + d + 1) := by
    rw [show 2 * c + d + 3 = (2 * c + d + 1) + 2 by omega, Nat.pow_add]
    omega
  have p3 : 2 ^ (b + 2 * c + d + 3) = 4 * 2 ^ (b + 2 * c + d + 1) := by
    rw [show b + 2 * c + d + 3 = (b + 2 * c + d + 1) + 2 by omega, Nat.pow_add]
    omega
  have p4 : 2 ^ (d + 3) = 4 * 2 ^ (d + 1) := by
    rw [show d + 3 = (d + 1) + 2 by omega, Nat.pow_add]
    omega
  unfold fourSegConstPos fourSegConstNeg sprout
  rw [p1, p2, p3, p4]
  have t1 : 3 ^ (a + b + c + d) * (4 * bearer + 1)
      = 4 * (3 ^ (a + b + c + d) * bearer) + 3 ^ (a + b + c + d) := by
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm (3 ^ (a + b + c + d)) 4,
      Nat.mul_assoc]
  rw [t1]
  simp only [← Nat.mul_assoc] at h4 ⊢
  omega

/-! ## Part 2: Universal shrinking sealing of the four-segment green-start stand -/

/-- **Universal shrinking sealing:** every shrinking four-segment green-start vine-tip scion
candidate is sealed, for every Starting Seed. -/
theorem fourSeg_shrinking_sealed (a b c d seed : Nat)
    (hShrink : 2 ^ (2 * a + b + 2 * c + d + 2) ≤ 3 ^ (a + b + c + d)) :
    ¬ selfGrafting (fourSegWord a b c d) seed (a + b + c + d) := by
  apply all_shrinking_scion_candidates_sealed
  rw [fourSegWord_take_length, fourSegWord_totalDoublings, fourSegWord_length]
  exact hShrink

/-! ## Part 3: Universal outgrowing Balance Point characterization -/

/-- Core comparison: the Created Seed identity rewritten with the slope. -/
theorem fourSeg_outgrowing_core (a b c d seed bearer : Nat)
    (hOut : 2 ^ (2 * a + b + 2 * c + d + 2) > 3 ^ (a + b + c + d))
    (hWalk : followWord (fourSegWord a b c d) seed = some bearer) :
    3 ^ (a + b + c + d) * sprout bearer + fourSegConstPos a b c d
      = 3 ^ (a + b + c + d) * seed + (fourSegSlope a b c d * seed + fourSegConstNeg a b c d) := by
  have hId := fourSeg_createdSeed_identity a b c d seed bearer hWalk
  have hSlope : fourSegSlope a b c d + 3 ^ (a + b + c + d) = 2 ^ (2 * a + b + 2 * c + d + 2) := by
    unfold fourSegSlope
    omega
  rw [hId, ← hSlope, Nat.add_mul]
  omega

/-- Created Seed above Starting Seed exactly when the Starting Seed is above the Balance Point. -/
theorem fourSeg_outgrowing_createdSeed_gt_iff (a b c d seed bearer : Nat)
    (hOut : 2 ^ (2 * a + b + 2 * c + d + 2) > 3 ^ (a + b + c + d))
    (hWalk : followWord (fourSegWord a b c d) seed = some bearer) :
    sprout bearer > seed ↔
      fourSegConstPos a b c d < fourSegSlope a b c d * seed + fourSegConstNeg a b c d := by
  have hCore := fourSeg_outgrowing_core a b c d seed bearer hOut hWalk
  have hPowPos : 3 ^ (a + b + c + d) > 0 := Nat.pow_pos (by decide : 3 > 0)
  constructor
  · intro hGt
    have : 3 ^ (a + b + c + d) * sprout bearer > 3 ^ (a + b + c + d) * seed :=
      Nat.mul_lt_mul_of_pos_left hGt hPowPos
    omega
  · intro hBal
    have : 3 ^ (a + b + c + d) * sprout bearer > 3 ^ (a + b + c + d) * seed := by omega
    exact Nat.lt_of_mul_lt_mul_left this

/-- Created Seed equals Starting Seed exactly when the Starting Seed sits on the Balance Point. -/
theorem fourSeg_outgrowing_createdSeed_eq_iff (a b c d seed bearer : Nat)
    (hOut : 2 ^ (2 * a + b + 2 * c + d + 2) > 3 ^ (a + b + c + d))
    (hWalk : followWord (fourSegWord a b c d) seed = some bearer) :
    sprout bearer = seed ↔
      fourSegSlope a b c d * seed + fourSegConstNeg a b c d = fourSegConstPos a b c d := by
  have hCore := fourSeg_outgrowing_core a b c d seed bearer hOut hWalk
  have hPowPos : 3 ^ (a + b + c + d) > 0 := Nat.pow_pos (by decide : 3 > 0)
  constructor
  · intro hEq
    rw [hEq] at hCore
    omega
  · intro hBal
    have : 3 ^ (a + b + c + d) * sprout bearer = 3 ^ (a + b + c + d) * seed := by omega
    exact Nat.eq_of_mul_eq_mul_left hPowPos this

/-- If the Created Seed differs from the Starting Seed on every successful walk to the vine-tip
bearer, the vine-tip scion candidate is sealed. -/
theorem fourSeg_sealed_of_createdSeed_ne (a b c d seed : Nat)
    (hNe : ∀ bearer, followWord (fourSegWord a b c d) seed = some bearer → sprout bearer ≠ seed) :
    ¬ selfGrafting (fourSegWord a b c d) seed (a + b + c + d) := by
  intro hGraft
  rcases hGraft with ⟨_, _, bearer, hNode, hSprout⟩
  unfold nodeAtStep at hNode
  rw [fourSegWord_take_length] at hNode
  exact hNe bearer hNode hSprout

/-! ## Part 4: The Balance Point numerator is positive -/

/-- `4^k = 2^(2k)`. -/
theorem four_pow_eq_two_pow' (k : Nat) : 4 ^ k = 2 ^ (2 * k) := by
  rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul]

theorem two_pow_pos' (k : Nat) : 0 < 2 ^ k := Nat.pow_pos (by decide)
theorem three_pow_pos' (k : Nat) : 0 < 3 ^ k := Nat.pow_pos (by decide)

/-- For `c ≥ 1`, `4^c ≥ 3^c + 4^(c-1)` in the form `4^c ≥ 3^c + 2^(2c-2)`. -/
theorem four_pow_ge_three_pow_add (c : Nat) (hc : c ≥ 1) :
    3 ^ c + 2 ^ (2 * c - 2) ≤ 4 ^ c := by
  obtain ⟨e, rfl⟩ : ∃ e, c = e + 1 := ⟨c - 1, by omega⟩
  have h3 : 3 ^ e ≤ 4 ^ e := Nat.pow_le_pow_left (by decide) e
  have h4 : 4 ^ (e + 1) = 4 * 4 ^ e := by rw [Nat.pow_succ]; ac_rfl
  have h3s : 3 ^ (e + 1) = 3 * 3 ^ e := by rw [Nat.pow_succ]; ac_rfl
  have hsplit : 4 * 4 ^ e = 3 * 4 ^ e + 4 ^ e := by omega
  have hpow : 2 ^ (2 * (e + 1) - 2) = 4 ^ e := by
    rw [show 2 * (e + 1) - 2 = 2 * e by omega, ← four_pow_eq_two_pow']
  rw [hpow, h4, h3s]
  omega

/-- `3^(b+1) ≥ 2^(b+2)` for every `b`. -/
theorem three_pow_ge_two_pow_shift (b : Nat) (hb : b ≥ 1) : 2 ^ (b + 2) ≤ 3 ^ (b + 1) := by
  obtain ⟨e, rfl⟩ : ∃ e, b = e + 1 := ⟨b - 1, by omega⟩
  induction e with
  | zero => decide
  | succ e ih =>
    have h1 : 2 ^ (e + 1 + 1 + 2) = 2 * 2 ^ (e + 1 + 2) := by
      rw [show e + 1 + 1 + 2 = (e + 1 + 2) + 1 by omega, Nat.pow_succ]; ac_rfl
    have h2 : 3 ^ (e + 1 + 1 + 1) = 3 * 3 ^ (e + 1 + 1) := by rw [Nat.pow_succ]; ac_rfl
    rw [h1, h2]
    have := ih (by omega)
    omega

/-- The inner Balance Point numerator
`A = 2^(2a+b+2c-1) - 2^(b+2c) * 3^a + 2^(2c) * 3^(a+b) - 3^(a+b+c)`, written subtraction-free
as `fourSegInnerPos = fourSegInnerNeg + A`. -/
def fourSegInnerPos (a b c : Nat) : Nat :=
  2 ^ (2 * a + b + 2 * c - 1) + 2 ^ (2 * c) * 3 ^ (a + b)

def fourSegInnerNeg (a b c : Nat) : Nat :=
  2 ^ (b + 2 * c) * 3 ^ a + 3 ^ (a + b + c)

/-- For `a ≥ 5`, `3^a ≤ 2^(2a-1)`. -/
theorem three_pow_le_two_pow_odd (a : Nat) (ha : a ≥ 5) : 3 ^ a ≤ 2 ^ (2 * a - 1) := by
  obtain ⟨e, rfl⟩ : ∃ e, a = e + 5 := ⟨a - 5, by omega⟩
  induction e with
  | zero => decide
  | succ e ih =>
    have ih' := ih (by omega)
    have h1 : 3 ^ (e + 1 + 5) = 3 * 3 ^ (e + 5) := by rw [Nat.pow_succ]; ac_rfl
    have h2 : 2 ^ (2 * (e + 1 + 5) - 1) = 4 * 2 ^ (2 * (e + 5) - 1) := by
      rw [show 2 * (e + 1 + 5) - 1 = (2 * (e + 5) - 1) + 2 by omega, Nat.pow_add]
      ac_rfl
    rw [h1, h2]
    omega

theorem fourSeg_inner_pos_ge_neg (a b c : Nat) (ha : a ≥ 1) (hb : b ≥ 1) (hc : c ≥ 1) :
    fourSegInnerNeg a b c ≤ fourSegInnerPos a b c := by
  unfold fourSegInnerPos fourSegInnerNeg
  have hgap := four_pow_ge_three_pow_add c hc
  have hshift := three_pow_ge_two_pow_shift b hb
  -- `2^(2a+b+2c-1) = 2^(2a-1) * 2^(b+2c)`
  have hlead : 2 ^ (2 * a + b + 2 * c - 1) = 2 ^ (2 * a - 1) * 2 ^ (b + 2 * c) := by
    rw [← Nat.pow_add]; congr 1; omega
  have h4c : 2 ^ (2 * c) = 4 ^ c := (four_pow_eq_two_pow' c).symm
  rcases (by omega : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a ≥ 5) with h | h | h | h | h
  · subst h
    -- A + 2^(b+2c) = 3^(b+1) * (4^c - 3^c) + ... ; show 2^(b+2c) + neg ≤ pos
    have e1 : 2 ^ (2 * 1 - 1) = 2 := rfl
    rw [hlead, e1]
    have q1 : 3 ^ (1 + b) = 3 * 3 ^ b := by rw [Nat.pow_add]
    have q2 : 3 ^ (1 + b + c) = 3 * 3 ^ b * 3 ^ c := by rw [Nat.pow_add, Nat.pow_add]
    have q3 : 3 ^ (1 : Nat) = 3 := rfl
    rw [q1, q2, q3, h4c]
    -- goal: 2^(b+2c)*3 + 3^(1+b+c) ≤ 2 * 2^(b+2c) + 4^c * 3^(1+b)
    -- i.e. 3 * 2^(b+2c) + 3 * 3^b * 3^c ≤ 2 * 2^(b+2c) + 4^c * (3 * 3^b)
    have hbc : 2 ^ (b + 2 * c) = 2 ^ b * 2 ^ (2 * c) := Nat.pow_add 2 b (2 * c)
    have hpow2 : 2 ^ (2 * c - 2) * 4 = 2 ^ (2 * c) := by
      rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add]; congr 1; omega
    -- 3^(b+1) * 2^(2c-2) ≥ 2^(b+2) * 2^(2c-2) = 2^(b+2c)
    have hmul : 2 ^ (b + 2) * 2 ^ (2 * c - 2) ≤ 3 ^ (b + 1) * 2 ^ (2 * c - 2) :=
      Nat.mul_le_mul_right _ hshift
    have hsum : 2 ^ (b + 2) * 2 ^ (2 * c - 2) = 2 ^ (b + 2 * c) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hsum] at hmul
    have hgapmul : 3 ^ (b + 1) * (3 ^ c + 2 ^ (2 * c - 2)) ≤ 3 ^ (b + 1) * 4 ^ c :=
      Nat.mul_le_mul_left _ hgap
    rw [Nat.mul_add] at hgapmul
    have hb1 : 3 ^ (b + 1) = 3 * 3 ^ b := by rw [Nat.pow_succ]; ac_rfl
    rw [hb1] at hmul hgapmul
    -- combine
    have c1 : 4 ^ c * (3 * 3 ^ b) = 3 * 3 ^ b * 4 ^ c := by ac_rfl
    rw [c1]
    omega
  · subst h
    -- a = 2: `2^(b+2c) + 9 * 3^b * 3^c ≤ 9 * 3^b * 4^c`
    have e1 : 2 ^ (2 * 2 - 1) = 8 := rfl
    rw [hlead, e1]
    have q1 : 3 ^ (2 + b) = 9 * 3 ^ b := by rw [Nat.pow_add]
    have q2 : 3 ^ (2 + b + c) = 9 * 3 ^ b * 3 ^ c := by rw [Nat.pow_add, Nat.pow_add]
    have q3 : 3 ^ (2 : Nat) = 9 := rfl
    rw [q1, q2, q3, h4c]
    -- `4 * 2^b ≤ 9 * 3^b`, hence `2^(b+2c) ≤ 9 * 3^b * 2^(2c-2)`
    have h2b : 2 ^ b ≤ 3 ^ b := Nat.pow_le_pow_left (by decide) b
    have hcmp : 4 * 2 ^ b ≤ 9 * 3 ^ b := by omega
    have hmul : (4 * 2 ^ b) * 2 ^ (2 * c - 2) ≤ (9 * 3 ^ b) * 2 ^ (2 * c - 2) :=
      Nat.mul_le_mul_right _ hcmp
    have hsum : (4 * 2 ^ b) * 2 ^ (2 * c - 2) = 2 ^ (b + 2 * c) := by
      have e4 : (4 : Nat) * 2 ^ b = 2 ^ (b + 2) := by
        rw [Nat.pow_add]
        show 4 * 2 ^ b = 2 ^ b * 4
        exact Nat.mul_comm 4 (2 ^ b)
      rw [e4, ← Nat.pow_add]
      congr 1
      omega
    rw [hsum] at hmul
    have hgapmul : (9 * 3 ^ b) * (3 ^ c + 2 ^ (2 * c - 2)) ≤ (9 * 3 ^ b) * 4 ^ c :=
      Nat.mul_le_mul_left _ hgap
    rw [Nat.mul_add] at hgapmul
    have c1 : 4 ^ c * (9 * 3 ^ b) = 9 * 3 ^ b * 4 ^ c := by ac_rfl
    have c2 : 2 ^ (b + 2 * c) * 9 = 9 * 2 ^ (b + 2 * c) := Nat.mul_comm _ _
    rw [c1, c2]
    omega
  · subst h
    -- a = 3: leading coefficient `32 ≥ 27`
    have e1 : 2 ^ (2 * 3 - 1) = 32 := rfl
    rw [hlead, e1]
    have q1 : 3 ^ (3 + b) = 27 * 3 ^ b := by rw [Nat.pow_add]
    have q2 : 3 ^ (3 + b + c) = 27 * 3 ^ b * 3 ^ c := by rw [Nat.pow_add, Nat.pow_add]
    have q3 : 3 ^ (3 : Nat) = 27 := rfl
    rw [q1, q2, q3, h4c]
    have h3c : 3 ^ c ≤ 4 ^ c := Nat.pow_le_pow_left (by decide) c
    have hmul : 27 * 3 ^ b * 3 ^ c ≤ 27 * 3 ^ b * 4 ^ c :=
      Nat.mul_le_mul_left _ h3c
    have c1 : 4 ^ c * (27 * 3 ^ b) = 27 * 3 ^ b * 4 ^ c := by ac_rfl
    have c2 : 2 ^ (b + 2 * c) * 27 = 27 * 2 ^ (b + 2 * c) := Nat.mul_comm _ _
    rw [c1, c2]
    omega
  · subst h
    -- a = 4: leading coefficient `128 ≥ 81`
    have e1 : 2 ^ (2 * 4 - 1) = 128 := rfl
    rw [hlead, e1]
    have q1 : 3 ^ (4 + b) = 81 * 3 ^ b := by rw [Nat.pow_add]
    have q2 : 3 ^ (4 + b + c) = 81 * 3 ^ b * 3 ^ c := by rw [Nat.pow_add, Nat.pow_add]
    have q3 : 3 ^ (4 : Nat) = 81 := rfl
    rw [q1, q2, q3, h4c]
    have h3c : 3 ^ c ≤ 4 ^ c := Nat.pow_le_pow_left (by decide) c
    have hmul : 81 * 3 ^ b * 3 ^ c ≤ 81 * 3 ^ b * 4 ^ c :=
      Nat.mul_le_mul_left _ h3c
    have c1 : 4 ^ c * (81 * 3 ^ b) = 81 * 3 ^ b * 4 ^ c := by ac_rfl
    have c2 : 2 ^ (b + 2 * c) * 81 = 81 * 2 ^ (b + 2 * c) := Nat.mul_comm _ _
    rw [c1, c2]
    omega
  · -- a ≥ 5: `3^a ≤ 2^(2a-1)`
    have hbig : 3 ^ a ≤ 2 ^ (2 * a - 1) := three_pow_le_two_pow_odd a h
    rw [hlead, h4c]
    -- factor `4^c` out of the two leading terms of the negative side
    have hfac : 2 ^ (b + 2 * c) * 3 ^ a = 4 ^ c * (2 ^ b * 3 ^ a) := by
      rw [Nat.pow_add, four_pow_eq_two_pow']
      ac_rfl
    have hfac2 : 2 ^ (2 * a - 1) * 2 ^ (b + 2 * c) = 4 ^ c * (2 ^ (2 * a - 1) * 2 ^ b) := by
      rw [Nat.pow_add, four_pow_eq_two_pow']
      ac_rfl
    rw [hfac, hfac2]
    have hcmp : 2 ^ b * 3 ^ a ≤ 2 ^ (2 * a - 1) * 2 ^ b := by
      rw [Nat.mul_comm (2 ^ (2 * a - 1)) (2 ^ b)]
      exact Nat.mul_le_mul_left _ hbig
    have hB : 2 ^ b * 3 ^ a + 3 ^ (a + b) ≤ 2 ^ (2 * a - 1) * 2 ^ b + 3 ^ (a + b) := by omega
    have hmulB := Nat.mul_le_mul_left (4 ^ c) hB
    rw [Nat.mul_add, Nat.mul_add] at hmulB
    have h3c : 3 ^ c ≤ 4 ^ c := Nat.pow_le_pow_left (by decide) c
    have hlast : 3 ^ (a + b + c) = 3 ^ (a + b) * 3 ^ c := Nat.pow_add 3 (a + b) c
    rw [hlast]
    have hlast2 : 3 ^ (a + b) * 3 ^ c ≤ 3 ^ (a + b) * 4 ^ c := Nat.mul_le_mul_left _ h3c
    have c1 : 4 ^ c * 3 ^ (a + b) = 3 ^ (a + b) * 4 ^ c := Nat.mul_comm _ _
    rw [c1] at hmulB
    omega

/-- The Balance Point numerator splits off the last red run length:
`fourSegConstPos + 2^(d+3) * innerNeg = fourSegConstNeg + 2^(d+3) * innerPos + 3^(L+1)`. -/
theorem fourSeg_balanceNum_split (a b c d : Nat) (ha : a ≥ 1) :
    fourSegConstPos a b c d + 2 ^ (d + 3) * fourSegInnerNeg a b c
      = fourSegConstNeg a b c d + 2 ^ (d + 3) * fourSegInnerPos a b c
        + 3 ^ (a + b + c + d + 1) := by
  unfold fourSegConstPos fourSegConstNeg fourSegInnerPos fourSegInnerNeg
  simp only [Nat.mul_add]
  have e1 : 2 ^ (d + 3) * 2 ^ (2 * a + b + 2 * c - 1) = 2 ^ (2 * a + b + 2 * c + d + 2) := by
    rw [← Nat.pow_add]; congr 1; omega
  have e2 : 2 ^ (d + 3) * (2 ^ (2 * c) * 3 ^ (a + b)) = 2 ^ (2 * c + d + 3) * 3 ^ (a + b) := by
    rw [← Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
  have e3 : 2 ^ (d + 3) * (2 ^ (b + 2 * c) * 3 ^ a) = 2 ^ (b + 2 * c + d + 3) * 3 ^ a := by
    rw [← Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
  have e4 : 2 ^ (d + 3) * 3 ^ (a + b + c) = 2 ^ (d + 3) * 3 ^ (a + b + c) := rfl
  rw [e1, e2, e3]
  omega

/-- **The Balance Point numerator is at least `3^(L+1)`**, hence positive, for `a, b, c ≥ 1`. -/
theorem fourSeg_constNeg_add_le_constPos (a b c d : Nat) (ha : a ≥ 1) (hb : b ≥ 1) (hc : c ≥ 1) :
    fourSegConstNeg a b c d + 3 ^ (a + b + c + d + 1) ≤ fourSegConstPos a b c d := by
  have hsplit := fourSeg_balanceNum_split a b c d ha
  have hinner := fourSeg_inner_pos_ge_neg a b c ha hb hc
  have hmul : 2 ^ (d + 3) * fourSegInnerNeg a b c ≤ 2 ^ (d + 3) * fourSegInnerPos a b c :=
    Nat.mul_le_mul_left _ hinner
  omega

theorem fourSeg_balanceNum_pos (a b c d : Nat) (ha : a ≥ 1) (hb : b ≥ 1) (hc : c ≥ 1) :
    fourSegConstNeg a b c d < fourSegConstPos a b c d := by
  have := fourSeg_constNeg_add_le_constPos a b c d ha hb hc
  have := three_pow_pos' (a + b + c + d + 1)
  omega

/-- In a shrinking column (`2^(D+2) ≤ 3^L`) the Balance Point equation reads
`fourSegConstPos + seed * (3^L - 2^(D+2)) = fourSegConstNeg`. No positive Starting Seed
satisfies it, because the Balance Point numerator is positive. -/
theorem fourSeg_shrinking_balance_never_positive_int (a b c d seed : Nat)
    (ha : a ≥ 1) (hb : b ≥ 1) (hc : c ≥ 1) (_hSeed : seed ≥ 1)
    (_hShrink : 2 ^ (2 * a + b + 2 * c + d + 2) ≤ 3 ^ (a + b + c + d)) :
    fourSegConstPos a b c d + seed * (3 ^ (a + b + c + d) - 2 ^ (2 * a + b + 2 * c + d + 2))
      ≠ fourSegConstNeg a b c d := by
  have := fourSeg_balanceNum_pos a b c d ha hb hc
  omega

/-! ## Part 5: An integer Balance Point forces an integral closed walk -/

/-- The slope `2^(D+2) - 3^L` is coprime to every power of three. -/
theorem fourSeg_slope_coprime_three_pow (a b c d k : Nat) (ha : a ≥ 1)
    (hOut : 2 ^ (2 * a + b + 2 * c + d + 2) > 3 ^ (a + b + c + d)) :
    Nat.Coprime (fourSegSlope a b c d) (3 ^ k) := by
  have hNot : ¬ 3 ∣ fourSegSlope a b c d := by
    intro hDvd
    have hPow : 3 ∣ 3 ^ (a + b + c + d) :=
      ⟨3 ^ (a + b + c + d - 1), by rw [← Nat.pow_succ']; congr 1; omega⟩
    have hSum : 3 ∣ fourSegSlope a b c d + 3 ^ (a + b + c + d) := Nat.dvd_add hDvd hPow
    have hEq : fourSegSlope a b c d + 3 ^ (a + b + c + d) = 2 ^ (2 * a + b + 2 * c + d + 2) := by
      unfold fourSegSlope; omega
    rw [hEq] at hSum
    exact three_not_dvd_two_pow _ hSum
  have hgcd : Nat.gcd 3 (fourSegSlope a b c d) = 1 := by
    have hdvd : Nat.gcd 3 (fourSegSlope a b c d) ∣ 3 := Nat.gcd_dvd_left _ _
    have hle : Nat.gcd 3 (fourSegSlope a b c d) ≤ 3 := Nat.le_of_dvd (by decide) hdvd
    have hpos : 0 < Nat.gcd 3 (fourSegSlope a b c d) := Nat.gcd_pos_of_pos_left _ (by decide)
    rcases (by omega : Nat.gcd 3 (fourSegSlope a b c d) = 1 ∨ Nat.gcd 3 (fourSegSlope a b c d) = 2 ∨
        Nat.gcd 3 (fourSegSlope a b c d) = 3) with h | h | h
    · exact h
    · exfalso
      have h2 : 2 ∣ 3 := h ▸ hdvd
      omega
    · exact absurd (h ▸ Nat.gcd_dvd_right 3 (fourSegSlope a b c d)) hNot
  have hcop : Nat.Coprime 3 (fourSegSlope a b c d) := hgcd
  exact (Nat.Coprime.pow_left k hcop).symm

/-- If the slope times `x` is divisible by `3^k`, then `3^k` divides `x`. -/
theorem fourSeg_cancel_slope (a b c d k x : Nat) (ha : a ≥ 1)
    (hOut : 2 ^ (2 * a + b + 2 * c + d + 2) > 3 ^ (a + b + c + d))
    (h : 3 ^ k ∣ fourSegSlope a b c d * x) : 3 ^ k ∣ x :=
  Nat.Coprime.dvd_of_dvd_mul_left (fourSeg_slope_coprime_three_pow a b c d k ha hOut).symm h

/-- Auxiliary numerator after the first green run:
`H1 = 2^(2c+d+3) * 3^b + 4 * 3^(b+c+d) - 2^(b+2c+d+3) - 2^(d+3) * 3^(b+c)`, split into
positive and negative parts. -/
def fourSegH1Pos (b c d : Nat) : Nat :=
  2 ^ (2 * c + d + 3) * 3 ^ b + 4 * 3 ^ (b + c + d)

def fourSegH1Neg (b c d : Nat) : Nat :=
  2 ^ (b + 2 * c + d + 3) + 2 ^ (d + 3) * 3 ^ (b + c)

/-- Auxiliary numerator after the first red run. -/
def fourSegH2Pos (a c d : Nat) : Nat :=
  2 ^ (2 * a + 2 * c + d + 3) + 4 ^ (a + 1) * 3 ^ (c + d)

def fourSegH2Neg (a c d : Nat) : Nat :=
  2 ^ (2 * a + d + 3) * 3 ^ c + 2 * 3 ^ (a + c + d)

/-- Auxiliary numerator after the second green run. -/
def fourSegH3Pos (a b d : Nat) : Nat :=
  2 ^ b * 4 ^ (a + 1) * 3 ^ d + 2 * 3 ^ (a + b + d)

def fourSegH3Neg (a b d : Nat) : Nat :=
  2 ^ (2 * a + b + d + 3) + 2 ^ (b + 1) * 3 ^ (a + d)

/-- Auxiliary numerator after the second red run. -/
def fourSegH4Pos (a b c : Nat) : Nat :=
  2 ^ (b + 2 * c) * 4 ^ (a + 1) + 2 * 4 ^ c * 3 ^ (a + b)

def fourSegH4Neg (a b c : Nat) : Nat :=
  2 ^ (b + 1 + 2 * c) * 3 ^ a + 2 * 3 ^ (a + b + c)

/-- **Divisibility after the first green run:**
`slope * (seed - 1) + 3^a * H1Neg = 3^a * H1Pos`. -/
theorem fourSeg_divisibility_first_green (a b c d seed : Nat) (_ha : a ≥ 1)
    (hSeed : seed ≥ 1)
    (hOut : 2 ^ (2 * a + b + 2 * c + d + 2) > 3 ^ (a + b + c + d))
    (hBal : fourSegSlope a b c d * seed + fourSegConstNeg a b c d = fourSegConstPos a b c d) :
    fourSegSlope a b c d * (seed - 1) + 3 ^ a * fourSegH1Neg b c d
      = 3 ^ a * fourSegH1Pos b c d := by
  have hS : fourSegSlope a b c d + 3 ^ (a + b + c + d) = 2 ^ (2 * a + b + 2 * c + d + 2) := by
    unfold fourSegSlope; omega
  have hsplit : fourSegSlope a b c d * seed
      = fourSegSlope a b c d * (seed - 1) + fourSegSlope a b c d := by
    conv => lhs; rw [show seed = (seed - 1) + 1 by omega]
    rw [Nat.mul_add, Nat.mul_one]
  -- expand everything into monomials
  unfold fourSegConstPos fourSegConstNeg at hBal
  unfold fourSegH1Pos fourSegH1Neg
  simp only [Nat.mul_add]
  have e1 : 3 ^ a * (2 ^ (2 * c + d + 3) * 3 ^ b) = 2 ^ (2 * c + d + 3) * 3 ^ (a + b) := by
    calc 3 ^ a * (2 ^ (2 * c + d + 3) * 3 ^ b)
        = 2 ^ (2 * c + d + 3) * (3 ^ a * 3 ^ b) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (3 ^ a) (2 ^ (2 * c + d + 3)), Nat.mul_assoc]
      _ = 2 ^ (2 * c + d + 3) * 3 ^ (a + b) := by rw [← Nat.pow_add]
  have e2 : 3 ^ a * (4 * 3 ^ (b + c + d)) = 4 * 3 ^ (a + b + c + d) := by
    rw [show a + b + c + d = a + (b + c + d) by omega, Nat.pow_add, Nat.mul_left_comm,
      show b + c + d = (b + c) + d by omega, Nat.pow_add,
      Nat.pow_add, Nat.mul_assoc,
      show b + c + d = b + (c + d) by omega, Nat.pow_add, Nat.pow_add]
  have e3 : 3 ^ a * 2 ^ (b + 2 * c + d + 3) = 2 ^ (b + 2 * c + d + 3) * 3 ^ a := Nat.mul_comm _ _
  have e4 : 3 ^ a * (2 ^ (d + 3) * 3 ^ (b + c)) = 2 ^ (d + 3) * 3 ^ (a + b + c) := by
    calc 3 ^ a * (2 ^ (d + 3) * 3 ^ (b + c))
        = 2 ^ (d + 3) * (3 ^ a * 3 ^ (b + c)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (3 ^ a) (2 ^ (d + 3)), Nat.mul_assoc]
      _ = 2 ^ (d + 3) * 3 ^ (a + b + c) := by
          rw [← Nat.pow_add, show a + b + c = a + (b + c) by omega]
  have e5 : 3 ^ (a + b + c + d + 1) = 3 * 3 ^ (a + b + c + d) := by
    rw [Nat.pow_succ, Nat.mul_comm]
  rw [e1, e2, e3, e4]
  rw [e5] at hBal
  omega

/-- If `x + k * m = k * n`, then `k` divides `x`. -/
theorem dvd_of_add_mul_eq_mul {k m n x : Nat} (h : x + k * m = k * n) : k ∣ x := by
  by_cases hmn : m ≤ n
  · refine ⟨n - m, ?_⟩
    rw [Nat.mul_sub]
    omega
  · rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simp at h
      subst h
      exact ⟨0, rfl⟩
    · exfalso
      have hlt : n < m := by omega
      have := Nat.mul_lt_mul_of_pos_left hlt hk
      omega

/-- **The first green run of an integer Balance Point lands on an integer node:**
`3^a` divides `seed - 1`. -/
theorem fourSeg_first_green_dvd (a b c d seed : Nat) (ha : a ≥ 1)
    (hSeed : seed ≥ 1)
    (hOut : 2 ^ (2 * a + b + 2 * c + d + 2) > 3 ^ (a + b + c + d))
    (hBal : fourSegSlope a b c d * seed + fourSegConstNeg a b c d = fourSegConstPos a b c d) :
    3 ^ a ∣ seed - 1 := by
  have hDiv := fourSeg_divisibility_first_green a b c d seed ha hSeed hOut hBal
  have hMul : 3 ^ a ∣ fourSegSlope a b c d * (seed - 1) :=
    dvd_of_add_mul_eq_mul (m := fourSegH1Neg b c d) (n := fourSegH1Pos b c d) hDiv
  exact fourSeg_cancel_slope a b c d a (seed - 1) ha hOut hMul

/-- Node reached after the first green run, defined arithmetically from the Starting Seed. -/
def fourSegNodeAfterFirstGreen (a seed : Nat) : Nat :=
  4 ^ a * ((seed - 1) / 3 ^ a) + 1

theorem fourSegNodeAfterFirstGreen_eq (a seed : Nat) (h : 3 ^ a ∣ seed - 1) :
    3 ^ a * (fourSegNodeAfterFirstGreen a seed - 1) = 4 ^ a * (seed - 1) := by
  unfold fourSegNodeAfterFirstGreen
  simp only [Nat.add_sub_cancel]
  rw [Nat.mul_left_comm, Nat.mul_div_cancel' h]

/-- Relation between the first green node and the Starting Seed, shifted by one:
`3^a * (u + 1) = 4^a * (seed - 1) + 2 * 3^a`. -/
theorem fourSegNodeAfterFirstGreen_plus (a seed : Nat) (h : 3 ^ a ∣ seed - 1) :
    3 ^ a * (fourSegNodeAfterFirstGreen a seed + 1)
      = 4 ^ a * (seed - 1) + 2 * 3 ^ a := by
  have hEq := fourSegNodeAfterFirstGreen_eq a seed h
  have hu : fourSegNodeAfterFirstGreen a seed ≥ 1 := by
    unfold fourSegNodeAfterFirstGreen; omega
  have : fourSegNodeAfterFirstGreen a seed + 1 = (fourSegNodeAfterFirstGreen a seed - 1) + 2 := by
    omega
  rw [this, Nat.mul_add, hEq, Nat.mul_comm (3 ^ a) 2]

/-- **Divisibility after the first red run**, subtraction-free:
`slope * (u + 1) + 4^a * H1Neg + 3^b * H2Neg = 4^a * H1Pos + 2 * slope + 3^b * H2Pos`
combined with the previous identity. Stated directly for `u`. -/
theorem fourSeg_divisibility_first_red (a b c d seed : Nat) (ha : a ≥ 1)
    (hSeed : seed ≥ 1)
    (hOut : 2 ^ (2 * a + b + 2 * c + d + 2) > 3 ^ (a + b + c + d))
    (hBal : fourSegSlope a b c d * seed + fourSegConstNeg a b c d = fourSegConstPos a b c d)
    (hDvd : 3 ^ a ∣ seed - 1) :
    fourSegSlope a b c d * (fourSegNodeAfterFirstGreen a seed + 1) + 3 ^ b * fourSegH2Neg a c d
      = 3 ^ b * fourSegH2Pos a c d := by
  have hDiv := fourSeg_divisibility_first_green a b c d seed ha hSeed hOut hBal
  have hPlus := fourSegNodeAfterFirstGreen_plus a seed hDvd
  have hS : fourSegSlope a b c d + 3 ^ (a + b + c + d) = 2 ^ (2 * a + b + 2 * c + d + 2) := by
    unfold fourSegSlope; omega
  -- multiply the first divisibility by `4^a`
  have m1 := congrArg (fun x => 4 ^ a * x) hDiv
  have m2 := congrArg (fun x => fourSegSlope a b c d * x) hPlus
  simp only [Nat.mul_add] at m1 m2
  -- `3^a * (slope * (u + 1)) = 4^a * (slope * (seed - 1)) + 2 * 3^a * slope`
  have key : 3 ^ a * (fourSegSlope a b c d * (fourSegNodeAfterFirstGreen a seed + 1))
      = 4 ^ a * (fourSegSlope a b c d * (seed - 1)) + 2 * 3 ^ a * fourSegSlope a b c d := by
    calc 3 ^ a * (fourSegSlope a b c d * (fourSegNodeAfterFirstGreen a seed + 1))
        = fourSegSlope a b c d * (3 ^ a * (fourSegNodeAfterFirstGreen a seed + 1)) := by
          rw [Nat.mul_left_comm]
      _ = fourSegSlope a b c d * (4 ^ a * (seed - 1) + 2 * 3 ^ a) := by rw [hPlus]
      _ = 4 ^ a * (fourSegSlope a b c d * (seed - 1)) + 2 * 3 ^ a * fourSegSlope a b c d := by
          rw [Nat.mul_add]
          congr 1
          · rw [Nat.mul_left_comm]
          · simp only [Nat.mul_comm]
  -- combine with `m1`
  have key2 : 3 ^ a * (fourSegSlope a b c d * (fourSegNodeAfterFirstGreen a seed + 1))
      + 3 ^ a * (4 ^ a * fourSegH1Neg b c d)
      = 3 ^ a * (4 ^ a * fourSegH1Pos b c d) + 3 ^ a * (2 * fourSegSlope a b c d) := by
    have r1 : 4 ^ a * (3 ^ a * fourSegH1Neg b c d) = 3 ^ a * (4 ^ a * fourSegH1Neg b c d) := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (4 ^ a) (3 ^ a)]
    have r2 : 4 ^ a * (3 ^ a * fourSegH1Pos b c d) = 3 ^ a * (4 ^ a * fourSegH1Pos b c d) := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (4 ^ a) (3 ^ a)]
    rw [r1, r2] at m1
    have r3 : 2 * 3 ^ a * fourSegSlope a b c d = 3 ^ a * (2 * fourSegSlope a b c d) := by
      rw [Nat.mul_comm 2 (3 ^ a), Nat.mul_assoc]
    omega
  have cancel : fourSegSlope a b c d * (fourSegNodeAfterFirstGreen a seed + 1)
      + 4 ^ a * fourSegH1Neg b c d
      = 4 ^ a * fourSegH1Pos b c d + 2 * fourSegSlope a b c d := by
    have hpos : 0 < 3 ^ a := Nat.pow_pos (by decide)
    have := key2
    rw [← Nat.mul_add, ← Nat.mul_add] at this
    exact Nat.eq_of_mul_eq_mul_left hpos this
  -- algebraic identity between the auxiliary numerators
  have alg : (4 ^ a * fourSegH1Pos b c d + 2 * fourSegSlope a b c d) + 3 ^ b * fourSegH2Neg a c d
      = 4 ^ a * fourSegH1Neg b c d + 3 ^ b * fourSegH2Pos a c d := by
    unfold fourSegH1Pos fourSegH1Neg fourSegH2Pos fourSegH2Neg
    have hS2 : 2 * fourSegSlope a b c d + 2 * 3 ^ (a + b + c + d)
        = 2 ^ (2 * a + b + 2 * c + d + 3) := by
      have : 2 * 2 ^ (2 * a + b + 2 * c + d + 2) = 2 ^ (2 * a + b + 2 * c + d + 3) := by
        rw [show 2 * a + b + 2 * c + d + 3 = (2 * a + b + 2 * c + d + 2) + 1 by omega, Nat.pow_succ,
          Nat.mul_comm]
        congr 1
      have hs : fourSegSlope a b c d + 3 ^ (a + b + c + d) = 2 ^ (2 * a + b + 2 * c + d + 2) := by
        unfold fourSegSlope; omega
      have hs2 := congrArg (fun x => 2 * x) hs
      simp only [Nat.mul_add] at hs2
      omega
    simp only [Nat.mul_add]
    have f1 : 4 ^ a * (2 ^ (2 * c + d + 3) * 3 ^ b) = 3 ^ b * 2 ^ (2 * a + 2 * c + d + 3) := by
      rw [four_pow_eq_two_pow', ← Nat.mul_assoc, ← Nat.pow_add]
      rw [show 2 * a + (2 * c + d + 3) = 2 * a + 2 * c + d + 3 by omega]
      exact Nat.mul_comm _ _
    have f2 : 4 ^ a * (4 * 3 ^ (b + c + d)) = 4 ^ (a + 1) * 3 ^ (b + c + d) := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    have f3 : 4 ^ a * 2 ^ (b + 2 * c + d + 3) = 2 ^ (2 * a + b + 2 * c + d + 3) := by
      rw [four_pow_eq_two_pow', ← Nat.pow_add,
        show 2 * a + (b + 2 * c + d + 3) = 2 * a + b + 2 * c + d + 3 by omega]
    have f4 : 4 ^ a * (2 ^ (d + 3) * 3 ^ (b + c)) = 2 ^ (2 * a + d + 3) * 3 ^ (b + c) := by
      rw [four_pow_eq_two_pow', ← Nat.mul_assoc, ← Nat.pow_add,
        show 2 * a + (d + 3) = 2 * a + d + 3 by omega]
    have f5 : 3 ^ b * (2 ^ (2 * a + d + 3) * 3 ^ c) = 2 ^ (2 * a + d + 3) * 3 ^ (b + c) := by
      rw [Nat.pow_add, Nat.mul_left_comm, ← Nat.pow_add (a := 3)]
    have f6 : 3 ^ b * (2 * 3 ^ (a + c + d)) = 2 * 3 ^ (a + b + c + d) := by
      rw [show a + b + c + d = b + (a + c + d) by omega, Nat.pow_add, Nat.mul_left_comm, ← Nat.pow_add, ← Nat.pow_add, show a + c + d = (a + c) + d by omega]
    have f7 : 3 ^ b * 2 ^ (2 * a + 2 * c + d + 3) = 3 ^ b * 2 ^ (2 * a + 2 * c + d + 3) := rfl
    have f8 : 3 ^ b * (4 ^ (a + 1) * 3 ^ (c + d)) = 4 ^ (a + 1) * 3 ^ (b + c + d) := by
      rw [show b + c + d = b + (c + d) by omega, Nat.pow_add, Nat.pow_succ, Nat.mul_left_comm, ← Nat.pow_add]
    rw [f1, f2, f3, f4, f5, f6, f8]
    omega
  omega


/-- **The first red run of an integer Balance Point starts from a node with `3^b ∣ u + 1`.** -/
theorem fourSeg_first_red_dvd (a b c d seed : Nat) (ha : a ≥ 1)
    (hSeed : seed ≥ 1)
    (hOut : 2 ^ (2 * a + b + 2 * c + d + 2) > 3 ^ (a + b + c + d))
    (hBal : fourSegSlope a b c d * seed + fourSegConstNeg a b c d = fourSegConstPos a b c d)
    (hDvd : 3 ^ a ∣ seed - 1) :
    3 ^ b ∣ fourSegNodeAfterFirstGreen a seed + 1 := by
  have hDiv := fourSeg_divisibility_first_red a b c d seed ha hSeed hOut hBal hDvd
  have hMul : 3 ^ b ∣ fourSegSlope a b c d * (fourSegNodeAfterFirstGreen a seed + 1) :=
    dvd_of_add_mul_eq_mul (m := fourSegH2Neg a c d) (n := fourSegH2Pos a c d) hDiv
  exact fourSeg_cancel_slope a b c d b _ ha hOut hMul

/-- Node reached after the first red run, defined arithmetically. -/
def fourSegNodeAfterFirstRed (a b seed : Nat) : Nat :=
  2 ^ b * ((fourSegNodeAfterFirstGreen a seed + 1) / 3 ^ b) - 1

/-- `3^b * (v + 1) = 2^b * (u + 1)`. -/
theorem fourSegNodeAfterFirstRed_plus (a b seed : Nat)
    (h : 3 ^ b ∣ fourSegNodeAfterFirstGreen a seed + 1) :
    3 ^ b * (fourSegNodeAfterFirstRed a b seed + 1)
      = 2 ^ b * (fourSegNodeAfterFirstGreen a seed + 1) := by
  unfold fourSegNodeAfterFirstRed
  have hpos : 0 < (fourSegNodeAfterFirstGreen a seed + 1) / 3 ^ b := by
    apply Nat.div_pos
    · exact Nat.le_of_dvd (by omega) h
    · exact Nat.pow_pos (by decide)
  have h2 : 0 < 2 ^ b * ((fourSegNodeAfterFirstGreen a seed + 1) / 3 ^ b) :=
    Nat.mul_pos (Nat.pow_pos (by decide)) hpos
  rw [Nat.sub_add_cancel h2, Nat.mul_left_comm, Nat.mul_div_cancel' h]



/-- Relation between the auxiliary numerators `H2` and `H3`, subtraction-free:
`2^b * H2Pos + 3^c * H3Neg = 2^b * H2Neg + 2 * slope + 3^c * H3Pos`. -/
theorem fourSeg_H2_H3_identity (a b c d : Nat)
    (hOut : 2 ^ (2 * a + b + 2 * c + d + 2) > 3 ^ (a + b + c + d)) :
    2 ^ b * fourSegH2Pos a c d + 3 ^ c * fourSegH3Neg a b d
      = 2 ^ b * fourSegH2Neg a c d + 2 * fourSegSlope a b c d + 3 ^ c * fourSegH3Pos a b d := by
  unfold fourSegH2Pos fourSegH2Neg fourSegH3Pos fourSegH3Neg
  have hs : fourSegSlope a b c d + 3 ^ (a + b + c + d) = 2 ^ (2 * a + b + 2 * c + d + 2) := by
    unfold fourSegSlope; omega
  have hs2 := congrArg (fun x => 2 * x) hs
  simp only [Nat.mul_add] at hs2
  have hdbl : 2 * 2 ^ (2 * a + b + 2 * c + d + 2) = 2 ^ (2 * a + b + 2 * c + d + 3) := by
    rw [show 2 * a + b + 2 * c + d + 3 = (2 * a + b + 2 * c + d + 2) + 1 by omega, Nat.pow_succ,
      Nat.mul_comm]
    congr 1
  simp only [Nat.mul_add]
  -- normalize monomials
  have g1 : 2 ^ b * 2 ^ (2 * a + 2 * c + d + 3) = 2 ^ (2 * a + b + 2 * c + d + 3) := by
    rw [← Nat.pow_add]; congr 1; omega
  have g2 : 2 ^ b * (4 ^ (a + 1) * 3 ^ (c + d)) = 2 ^ b * 4 ^ (a + 1) * 3 ^ (c + d) := by
    rw [Nat.mul_assoc]
  have g3 : 3 ^ c * 2 ^ (2 * a + b + d + 3) = 2 ^ (2 * a + b + d + 3) * 3 ^ c := Nat.mul_comm _ _
  have g4 : 3 ^ c * (2 ^ (b + 1) * 3 ^ (a + d)) = 2 ^ (b + 1) * 3 ^ (a + c + d) := by
    rw [Nat.mul_left_comm, ← Nat.pow_add, show c + (a + d) = a + c + d by omega]
  have g5 : 2 ^ b * (2 ^ (2 * a + d + 3) * 3 ^ c) = 2 ^ (2 * a + b + d + 3) * 3 ^ c := by
    rw [← Nat.mul_assoc, ← Nat.pow_add, show b + (2 * a + d + 3) = 2 * a + b + d + 3 by omega]
  have g6 : 2 ^ b * (2 * 3 ^ (a + c + d)) = 2 ^ (b + 1) * 3 ^ (a + c + d) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ b) 2, Nat.pow_succ']
  have g7 : 3 ^ c * (2 ^ b * 4 ^ (a + 1) * 3 ^ d) = 2 ^ b * 4 ^ (a + 1) * 3 ^ (c + d) := by
    rw [Nat.pow_succ, Nat.pow_add (a := 3)]
    ac_rfl
  have g8 : 3 ^ c * (2 * 3 ^ (a + b + d)) = 2 * 3 ^ (a + b + c + d) := by
    rw [Nat.mul_left_comm, ← Nat.pow_add, show c + (a + b + d) = a + b + c + d by omega]
  rw [g1, g2, g3, g4, g5, g6, g7, g8]
  omega


/-- `slope * (v + 1) + 2^b * H2Neg = 2^b * H2Pos`. -/
theorem fourSeg_divisibility_first_red_plus (a b c d seed : Nat) (ha : a ≥ 1)
    (hSeed : seed ≥ 1)
    (hOut : 2 ^ (2 * a + b + 2 * c + d + 2) > 3 ^ (a + b + c + d))
    (hBal : fourSegSlope a b c d * seed + fourSegConstNeg a b c d = fourSegConstPos a b c d)
    (hDvd : 3 ^ a ∣ seed - 1)
    (hDvd2 : 3 ^ b ∣ fourSegNodeAfterFirstGreen a seed + 1) :
    fourSegSlope a b c d * (fourSegNodeAfterFirstRed a b seed + 1)
        + 2 ^ b * fourSegH2Neg a c d
      = 2 ^ b * fourSegH2Pos a c d := by
  have hDiv := fourSeg_divisibility_first_red a b c d seed ha hSeed hOut hBal hDvd
  have hPlus := fourSegNodeAfterFirstRed_plus a b seed hDvd2
  have m1 := congrArg (fun x => 2 ^ b * x) hDiv
  have m2 := congrArg (fun x => fourSegSlope a b c d * x) hPlus
  simp only [Nat.mul_add] at m1 m2
  -- `3^b * (slope * (v+1)) = 2^b * (slope * (u+1))`
  have key : 3 ^ b * (fourSegSlope a b c d * (fourSegNodeAfterFirstRed a b seed + 1))
      = 2 ^ b * (fourSegSlope a b c d * (fourSegNodeAfterFirstGreen a seed + 1)) := by
    calc 3 ^ b * (fourSegSlope a b c d * (fourSegNodeAfterFirstRed a b seed + 1))
        = fourSegSlope a b c d * (3 ^ b * (fourSegNodeAfterFirstRed a b seed + 1)) := by
          rw [Nat.mul_left_comm]
      _ = fourSegSlope a b c d * (2 ^ b * (fourSegNodeAfterFirstGreen a seed + 1)) := by rw [hPlus]
      _ = 2 ^ b * (fourSegSlope a b c d * (fourSegNodeAfterFirstGreen a seed + 1)) := by
          rw [Nat.mul_left_comm]
  have key2 : 3 ^ b * (fourSegSlope a b c d * (fourSegNodeAfterFirstRed a b seed + 1))
      + 3 ^ b * (2 ^ b * fourSegH2Neg a c d)
      = 3 ^ b * (2 ^ b * fourSegH2Pos a c d) := by
    have r1 : 2 ^ b * (3 ^ b * fourSegH2Neg a c d) = 3 ^ b * (2 ^ b * fourSegH2Neg a c d) := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (2 ^ b) (3 ^ b)]
    have r2 : 2 ^ b * (3 ^ b * fourSegH2Pos a c d) = 3 ^ b * (2 ^ b * fourSegH2Pos a c d) := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (2 ^ b) (3 ^ b)]
    rw [r1, r2] at m1
    have key' : 2 ^ b * (fourSegSlope a b c d * fourSegNodeAfterFirstGreen a seed)
        + 2 ^ b * (fourSegSlope a b c d * 1)
        = 3 ^ b * (fourSegSlope a b c d * (fourSegNodeAfterFirstRed a b seed + 1)) := by
      have kk : 2 ^ b * (fourSegSlope a b c d * (fourSegNodeAfterFirstGreen a seed + 1))
          = 2 ^ b * (fourSegSlope a b c d * fourSegNodeAfterFirstGreen a seed)
            + 2 ^ b * (fourSegSlope a b c d * 1) := by
        rw [Nat.mul_add, Nat.mul_add]
      omega
    omega
  have hpos : 0 < 3 ^ b := Nat.pow_pos (by decide)
  rw [← Nat.mul_add] at key2
  exact Nat.eq_of_mul_eq_mul_left hpos key2

/-- The node after the first red run is at least `1`. -/
theorem fourSegNodeAfterFirstRed_pos (a b seed : Nat) (hb : b ≥ 1)
    (h : 3 ^ b ∣ fourSegNodeAfterFirstGreen a seed + 1) :
    fourSegNodeAfterFirstRed a b seed ≥ 1 := by
  unfold fourSegNodeAfterFirstRed
  have hpos : 0 < (fourSegNodeAfterFirstGreen a seed + 1) / 3 ^ b :=
    Nat.div_pos (Nat.le_of_dvd (by omega) h) (Nat.pow_pos (by decide))
  have h2 : 2 ≤ 2 ^ b * ((fourSegNodeAfterFirstGreen a seed + 1) / 3 ^ b) := by
    have hb : 2 ≤ 2 ^ b ∨ b = 0 := by
      rcases Nat.eq_zero_or_pos b with h0 | h0
      · exact Or.inr h0
      · left
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) h0
    rcases hb with hb | hb
    · exact Nat.le_trans hb (Nat.le_mul_of_pos_right _ hpos)
    · subst hb
      simp only [Nat.pow_zero, Nat.one_mul]
      omega
  omega


/-- **Divisibility after the first red run, shifted to `v - 1`:**
`slope * (v - 1) + 3^c * H3Neg = 3^c * H3Pos`. -/
theorem fourSeg_divisibility_second_green (a b c d seed : Nat) (ha : a ≥ 1) (hb : b ≥ 1)
    (hSeed : seed ≥ 1)
    (hOut : 2 ^ (2 * a + b + 2 * c + d + 2) > 3 ^ (a + b + c + d))
    (hBal : fourSegSlope a b c d * seed + fourSegConstNeg a b c d = fourSegConstPos a b c d)
    (hDvd : 3 ^ a ∣ seed - 1)
    (hDvd2 : 3 ^ b ∣ fourSegNodeAfterFirstGreen a seed + 1) :
    fourSegSlope a b c d * (fourSegNodeAfterFirstRed a b seed - 1)
        + 3 ^ c * fourSegH3Neg a b d
      = 3 ^ c * fourSegH3Pos a b d := by
  have hPlus := fourSeg_divisibility_first_red_plus a b c d seed ha hSeed hOut hBal hDvd hDvd2
  have hv := fourSegNodeAfterFirstRed_pos a b seed hb hDvd2
  have hshift : fourSegNodeAfterFirstRed a b seed + 1
      = (fourSegNodeAfterFirstRed a b seed - 1) + 2 := by omega
  rw [hshift, Nat.mul_add] at hPlus
  have hAlg := fourSeg_H2_H3_identity a b c d hOut
  have htwo : fourSegSlope a b c d * 2 = 2 * fourSegSlope a b c d := Nat.mul_comm _ _
  omega

/-- `3^c` divides `v - 1`. -/
theorem fourSeg_second_green_dvd (a b c d seed : Nat) (ha : a ≥ 1) (hb : b ≥ 1)
    (hSeed : seed ≥ 1)
    (hOut : 2 ^ (2 * a + b + 2 * c + d + 2) > 3 ^ (a + b + c + d))
    (hBal : fourSegSlope a b c d * seed + fourSegConstNeg a b c d = fourSegConstPos a b c d)
    (hDvd : 3 ^ a ∣ seed - 1)
    (hDvd2 : 3 ^ b ∣ fourSegNodeAfterFirstGreen a seed + 1) :
    3 ^ c ∣ fourSegNodeAfterFirstRed a b seed - 1 := by
  have hDiv := fourSeg_divisibility_second_green a b c d seed ha hb hSeed hOut hBal hDvd hDvd2
  have hMul : 3 ^ c ∣ fourSegSlope a b c d * (fourSegNodeAfterFirstRed a b seed - 1) :=
    dvd_of_add_mul_eq_mul (m := fourSegH3Neg a b d) (n := fourSegH3Pos a b d) hDiv
  exact fourSeg_cancel_slope a b c d c _ ha hOut hMul

/-- Node reached after the second green run, defined arithmetically. -/
def fourSegNodeAfterSecondGreen (a b c seed : Nat) : Nat :=
  4 ^ c * ((fourSegNodeAfterFirstRed a b seed - 1) / 3 ^ c) + 1

/-- `3^c * (w - 1) = 4^c * (v - 1)`. -/
theorem fourSegNodeAfterSecondGreen_minus (a b c seed : Nat)
    (h : 3 ^ c ∣ fourSegNodeAfterFirstRed a b seed - 1) :
    3 ^ c * (fourSegNodeAfterSecondGreen a b c seed - 1)
      = 4 ^ c * (fourSegNodeAfterFirstRed a b seed - 1) := by
  unfold fourSegNodeAfterSecondGreen
  simp only [Nat.add_sub_cancel]
  rw [Nat.mul_left_comm, Nat.mul_div_cancel' h]

/-- `3^c * (w + 1) = 4^c * (v - 1) + 2 * 3^c`. -/
theorem fourSegNodeAfterSecondGreen_plus (a b c seed : Nat)
    (h : 3 ^ c ∣ fourSegNodeAfterFirstRed a b seed - 1) :
    3 ^ c * (fourSegNodeAfterSecondGreen a b c seed + 1)
      = 4 ^ c * (fourSegNodeAfterFirstRed a b seed - 1) + 2 * 3 ^ c := by
  have hEq := fourSegNodeAfterSecondGreen_minus a b c seed h
  have hw : fourSegNodeAfterSecondGreen a b c seed ≥ 1 := by
    unfold fourSegNodeAfterSecondGreen; omega
  have : fourSegNodeAfterSecondGreen a b c seed + 1
      = (fourSegNodeAfterSecondGreen a b c seed - 1) + 2 := by omega
  rw [this, Nat.mul_add, hEq, Nat.mul_comm (3 ^ c) 2]



/-- Relation between the auxiliary numerators `H3` and `H4`, subtraction-free:
`4^c * H3Pos + 2 * slope + 3^d * H4Neg = 4^c * H3Neg + 3^d * H4Pos`. -/
theorem fourSeg_H3_H4_identity (a b c d : Nat)
    (hOut : 2 ^ (2 * a + b + 2 * c + d + 2) > 3 ^ (a + b + c + d)) :
    4 ^ c * fourSegH3Pos a b d + 2 * fourSegSlope a b c d + 3 ^ d * fourSegH4Neg a b c
      = 4 ^ c * fourSegH3Neg a b d + 3 ^ d * fourSegH4Pos a b c := by
  unfold fourSegH3Pos fourSegH3Neg fourSegH4Pos fourSegH4Neg
  have hs : fourSegSlope a b c d + 3 ^ (a + b + c + d) = 2 ^ (2 * a + b + 2 * c + d + 2) := by
    unfold fourSegSlope; omega
  have hs2 := congrArg (fun x => 2 * x) hs
  simp only [Nat.mul_add] at hs2
  have hdbl : 2 * 2 ^ (2 * a + b + 2 * c + d + 2) = 2 ^ (2 * a + b + 2 * c + d + 3) := by
    rw [show 2 * a + b + 2 * c + d + 3 = (2 * a + b + 2 * c + d + 2) + 1 by omega, Nat.pow_succ,
      Nat.mul_comm]
    congr 1
  simp only [Nat.mul_add]
  have g1 : 4 ^ c * (2 ^ b * 4 ^ (a + 1) * 3 ^ d) = 2 ^ b * 4 ^ (a + c + 1) * 3 ^ d := by
    have hp : 4 ^ c * 4 ^ (a + 1) = 4 ^ (a + c + 1) := by
      rw [← Nat.pow_add]; congr 1; omega
    calc 4 ^ c * (2 ^ b * 4 ^ (a + 1) * 3 ^ d)
        = 2 ^ b * (4 ^ c * 4 ^ (a + 1)) * 3 ^ d := by ac_rfl
      _ = 2 ^ b * 4 ^ (a + c + 1) * 3 ^ d := by rw [hp]
  have g2 : 4 ^ c * (2 * 3 ^ (a + b + d)) = 2 * 4 ^ c * 3 ^ (a + b + d) := by
    ac_rfl
  have g3 : 4 ^ c * 2 ^ (2 * a + b + d + 3) = 2 ^ (2 * a + b + 2 * c + d + 3) := by
    rw [four_pow_eq_two_pow', ← Nat.pow_add]
    congr 1; omega
  have g4 : 4 ^ c * (2 ^ (b + 1) * 3 ^ (a + d)) = 2 ^ (b + 1 + 2 * c) * 3 ^ (a + d) := by
    rw [four_pow_eq_two_pow', ← Nat.mul_assoc, ← Nat.pow_add]
    congr 2; omega
  have g5 : 3 ^ d * (2 ^ (b + 1 + 2 * c) * 3 ^ a) = 2 ^ (b + 1 + 2 * c) * 3 ^ (a + d) := by
    rw [Nat.mul_left_comm, ← Nat.pow_add, show d + a = a + d by omega]
  have g6 : 3 ^ d * (2 * 3 ^ (a + b + c)) = 2 * 3 ^ (a + b + c + d) := by
    rw [Nat.mul_left_comm, ← Nat.pow_add, show d + (a + b + c) = a + b + c + d by omega]
  have g7 : 3 ^ d * (2 ^ (b + 2 * c) * 4 ^ (a + 1)) = 2 ^ b * 4 ^ (a + c + 1) * 3 ^ d := by
    have hp : 2 ^ (b + 2 * c) * 4 ^ (a + 1) = 2 ^ b * 4 ^ (a + c + 1) := by
      rw [four_pow_eq_two_pow', four_pow_eq_two_pow', ← Nat.pow_add, ← Nat.pow_add]
      congr 1; omega
    calc 3 ^ d * (2 ^ (b + 2 * c) * 4 ^ (a + 1))
        = (2 ^ (b + 2 * c) * 4 ^ (a + 1)) * 3 ^ d := Nat.mul_comm _ _
      _ = 2 ^ b * 4 ^ (a + c + 1) * 3 ^ d := by rw [hp]
  have g8 : 3 ^ d * (2 * 4 ^ c * 3 ^ (a + b)) = 2 * 4 ^ c * 3 ^ (a + b + d) := by
    have hp : 3 ^ d * 3 ^ (a + b) = 3 ^ (a + b + d) := by
      rw [← Nat.pow_add]; congr 1; omega
    calc 3 ^ d * (2 * 4 ^ c * 3 ^ (a + b))
        = 2 * 4 ^ c * (3 ^ d * 3 ^ (a + b)) := by ac_rfl
      _ = 2 * 4 ^ c * 3 ^ (a + b + d) := by rw [hp]
  rw [g1, g2, g3, g4, g5, g6, g7, g8]
  omega


/-- `slope * (w - 1) + 4^c * H3Neg = 4^c * H3Pos`, obtained from the second green divisibility. -/
theorem fourSeg_divisibility_second_green_shift (a b c d seed : Nat) (ha : a ≥ 1) (hb : b ≥ 1)
    (hSeed : seed ≥ 1)
    (hOut : 2 ^ (2 * a + b + 2 * c + d + 2) > 3 ^ (a + b + c + d))
    (hBal : fourSegSlope a b c d * seed + fourSegConstNeg a b c d = fourSegConstPos a b c d)
    (hDvd : 3 ^ a ∣ seed - 1)
    (hDvd2 : 3 ^ b ∣ fourSegNodeAfterFirstGreen a seed + 1)
    (hDvd3 : 3 ^ c ∣ fourSegNodeAfterFirstRed a b seed - 1) :
    fourSegSlope a b c d * (fourSegNodeAfterSecondGreen a b c seed - 1)
        + 4 ^ c * fourSegH3Neg a b d
      = 4 ^ c * fourSegH3Pos a b d := by
  have hDiv := fourSeg_divisibility_second_green a b c d seed ha hb hSeed hOut hBal hDvd hDvd2
  have hMinus := fourSegNodeAfterSecondGreen_minus a b c seed hDvd3
  have m1 := congrArg (fun x => 4 ^ c * x) hDiv
  simp only [Nat.mul_add] at m1
  have key : 3 ^ c * (fourSegSlope a b c d * (fourSegNodeAfterSecondGreen a b c seed - 1))
      = 4 ^ c * (fourSegSlope a b c d * (fourSegNodeAfterFirstRed a b seed - 1)) := by
    calc 3 ^ c * (fourSegSlope a b c d * (fourSegNodeAfterSecondGreen a b c seed - 1))
        = fourSegSlope a b c d * (3 ^ c * (fourSegNodeAfterSecondGreen a b c seed - 1)) := by
          rw [Nat.mul_left_comm]
      _ = fourSegSlope a b c d * (4 ^ c * (fourSegNodeAfterFirstRed a b seed - 1)) := by rw [hMinus]
      _ = 4 ^ c * (fourSegSlope a b c d * (fourSegNodeAfterFirstRed a b seed - 1)) := by
          rw [Nat.mul_left_comm]
  have r1 : 4 ^ c * (3 ^ c * fourSegH3Neg a b d) = 3 ^ c * (4 ^ c * fourSegH3Neg a b d) := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (4 ^ c) (3 ^ c)]
  have r2 : 4 ^ c * (3 ^ c * fourSegH3Pos a b d) = 3 ^ c * (4 ^ c * fourSegH3Pos a b d) := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (4 ^ c) (3 ^ c)]
  rw [r1, r2] at m1
  have key2 : 3 ^ c * (fourSegSlope a b c d * (fourSegNodeAfterSecondGreen a b c seed - 1))
      + 3 ^ c * (4 ^ c * fourSegH3Neg a b d)
      = 3 ^ c * (4 ^ c * fourSegH3Pos a b d) := by
    rw [key]
    omega
  have hpos : 0 < 3 ^ c := Nat.pow_pos (by decide)
  rw [← Nat.mul_add] at key2
  exact Nat.eq_of_mul_eq_mul_left hpos key2

/-- **Divisibility after the second green run, shifted to `w + 1`:**
`slope * (w + 1) + 3^d * H4Neg = 3^d * H4Pos`. -/
theorem fourSeg_divisibility_second_red (a b c d seed : Nat) (ha : a ≥ 1) (hb : b ≥ 1)
    (hSeed : seed ≥ 1)
    (hOut : 2 ^ (2 * a + b + 2 * c + d + 2) > 3 ^ (a + b + c + d))
    (hBal : fourSegSlope a b c d * seed + fourSegConstNeg a b c d = fourSegConstPos a b c d)
    (hDvd : 3 ^ a ∣ seed - 1)
    (hDvd2 : 3 ^ b ∣ fourSegNodeAfterFirstGreen a seed + 1)
    (hDvd3 : 3 ^ c ∣ fourSegNodeAfterFirstRed a b seed - 1) :
    fourSegSlope a b c d * (fourSegNodeAfterSecondGreen a b c seed + 1)
        + 3 ^ d * fourSegH4Neg a b c
      = 3 ^ d * fourSegH4Pos a b c := by
  have hShift := fourSeg_divisibility_second_green_shift a b c d seed ha hb hSeed hOut hBal
    hDvd hDvd2 hDvd3
  have hw : fourSegNodeAfterSecondGreen a b c seed ≥ 1 := by
    unfold fourSegNodeAfterSecondGreen; omega
  have hsplit : fourSegSlope a b c d * (fourSegNodeAfterSecondGreen a b c seed + 1)
      = fourSegSlope a b c d * (fourSegNodeAfterSecondGreen a b c seed - 1)
        + 2 * fourSegSlope a b c d := by
    rw [show fourSegNodeAfterSecondGreen a b c seed + 1
        = (fourSegNodeAfterSecondGreen a b c seed - 1) + 2 by omega, Nat.mul_add, Nat.mul_comm _ 2]
  have hAlg := fourSeg_H3_H4_identity a b c d hOut
  omega

/-- `3^d` divides `w + 1`. -/
theorem fourSeg_second_red_dvd (a b c d seed : Nat) (ha : a ≥ 1) (hb : b ≥ 1)
    (hSeed : seed ≥ 1)
    (hOut : 2 ^ (2 * a + b + 2 * c + d + 2) > 3 ^ (a + b + c + d))
    (hBal : fourSegSlope a b c d * seed + fourSegConstNeg a b c d = fourSegConstPos a b c d)
    (hDvd : 3 ^ a ∣ seed - 1)
    (hDvd2 : 3 ^ b ∣ fourSegNodeAfterFirstGreen a seed + 1)
    (hDvd3 : 3 ^ c ∣ fourSegNodeAfterFirstRed a b seed - 1) :
    3 ^ d ∣ fourSegNodeAfterSecondGreen a b c seed + 1 := by
  have hDiv := fourSeg_divisibility_second_red a b c d seed ha hb hSeed hOut hBal hDvd hDvd2 hDvd3
  have hMul : 3 ^ d ∣ fourSegSlope a b c d * (fourSegNodeAfterSecondGreen a b c seed + 1) :=
    dvd_of_add_mul_eq_mul (m := fourSegH4Neg a b c) (n := fourSegH4Pos a b c) hDiv
  exact fourSeg_cancel_slope a b c d d _ ha hOut hMul

/-- Node reached after the second red run (the bearer), defined arithmetically. -/
def fourSegNodeAfterSecondRed (a b c d seed : Nat) : Nat :=
  2 ^ d * ((fourSegNodeAfterSecondGreen a b c seed + 1) / 3 ^ d) - 1

/-- `3^d * (z + 1) = 2^d * (w + 1)`. -/
theorem fourSegNodeAfterSecondRed_plus (a b c d seed : Nat)
    (h : 3 ^ d ∣ fourSegNodeAfterSecondGreen a b c seed + 1) :
    3 ^ d * (fourSegNodeAfterSecondRed a b c d seed + 1)
      = 2 ^ d * (fourSegNodeAfterSecondGreen a b c seed + 1) := by
  unfold fourSegNodeAfterSecondRed
  have hpos : 0 < (fourSegNodeAfterSecondGreen a b c seed + 1) / 3 ^ d :=
    Nat.div_pos (Nat.le_of_dvd (by omega) h) (Nat.pow_pos (by decide))
  have h2 : 0 < 2 ^ d * ((fourSegNodeAfterSecondGreen a b c seed + 1) / 3 ^ d) :=
    Nat.mul_pos (Nat.pow_pos (by decide)) hpos
  rw [Nat.sub_add_cancel h2, Nat.mul_left_comm, Nat.mul_div_cancel' h]


/-- `slope * (z + 1) + 2^d * H4Neg = 2^d * H4Pos`. -/
theorem fourSeg_bearer_divisibility (a b c d seed : Nat) (ha : a ≥ 1) (hb : b ≥ 1)
    (hSeed : seed ≥ 1)
    (hOut : 2 ^ (2 * a + b + 2 * c + d + 2) > 3 ^ (a + b + c + d))
    (hBal : fourSegSlope a b c d * seed + fourSegConstNeg a b c d = fourSegConstPos a b c d)
    (hDvd : 3 ^ a ∣ seed - 1)
    (hDvd2 : 3 ^ b ∣ fourSegNodeAfterFirstGreen a seed + 1)
    (hDvd3 : 3 ^ c ∣ fourSegNodeAfterFirstRed a b seed - 1)
    (hDvd4 : 3 ^ d ∣ fourSegNodeAfterSecondGreen a b c seed + 1) :
    fourSegSlope a b c d * (fourSegNodeAfterSecondRed a b c d seed + 1)
        + 2 ^ d * fourSegH4Neg a b c
      = 2 ^ d * fourSegH4Pos a b c := by
  have hDiv := fourSeg_divisibility_second_red a b c d seed ha hb hSeed hOut hBal hDvd hDvd2 hDvd3
  have hPlus := fourSegNodeAfterSecondRed_plus a b c d seed hDvd4
  have m1 := congrArg (fun x => 2 ^ d * x) hDiv
  simp only [Nat.mul_add] at m1
  have key : 3 ^ d * (fourSegSlope a b c d * (fourSegNodeAfterSecondRed a b c d seed + 1))
      = 2 ^ d * (fourSegSlope a b c d * (fourSegNodeAfterSecondGreen a b c seed + 1)) := by
    calc 3 ^ d * (fourSegSlope a b c d * (fourSegNodeAfterSecondRed a b c d seed + 1))
        = fourSegSlope a b c d * (3 ^ d * (fourSegNodeAfterSecondRed a b c d seed + 1)) := by
          rw [Nat.mul_left_comm]
      _ = fourSegSlope a b c d * (2 ^ d * (fourSegNodeAfterSecondGreen a b c seed + 1)) := by
          rw [hPlus]
      _ = 2 ^ d * (fourSegSlope a b c d * (fourSegNodeAfterSecondGreen a b c seed + 1)) := by
          rw [Nat.mul_left_comm]
  have r1 : 2 ^ d * (3 ^ d * fourSegH4Neg a b c) = 3 ^ d * (2 ^ d * fourSegH4Neg a b c) := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (2 ^ d) (3 ^ d)]
  have r2 : 2 ^ d * (3 ^ d * fourSegH4Pos a b c) = 3 ^ d * (2 ^ d * fourSegH4Pos a b c) := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (2 ^ d) (3 ^ d)]
  rw [r1, r2] at m1
  have key2 : 3 ^ d * (fourSegSlope a b c d * (fourSegNodeAfterSecondRed a b c d seed + 1))
      + 3 ^ d * (2 ^ d * fourSegH4Neg a b c)
      = 3 ^ d * (2 ^ d * fourSegH4Pos a b c) := by
    have kk : 2 ^ d * (fourSegSlope a b c d * (fourSegNodeAfterSecondGreen a b c seed + 1))
        = 2 ^ d * (fourSegSlope a b c d * fourSegNodeAfterSecondGreen a b c seed)
          + 2 ^ d * (fourSegSlope a b c d * 1) := by
      rw [Nat.mul_add, Nat.mul_add]
    rw [key]
    omega
  have hpos : 0 < 3 ^ d := Nat.pow_pos (by decide)
  rw [← Nat.mul_add] at key2
  exact Nat.eq_of_mul_eq_mul_left hpos key2

/-- Closing identity, subtraction-free:
`2^(d+2) * H4Pos + 3 * 3^L + constNeg = 2^(d+2) * H4Neg + 3 * 2^(D+2) + constPos`. -/
theorem fourSeg_H4_close_identity (a b c d : Nat) :
    2 ^ (d + 2) * fourSegH4Pos a b c + 3 * 3 ^ (a + b + c + d) + fourSegConstNeg a b c d
      = 2 ^ (d + 2) * fourSegH4Neg a b c + 3 * 2 ^ (2 * a + b + 2 * c + d + 2)
        + fourSegConstPos a b c d := by
  unfold fourSegH4Pos fourSegH4Neg fourSegConstNeg fourSegConstPos
  simp only [Nat.mul_add]
  have g1 : 2 ^ (d + 2) * (2 ^ (b + 2 * c) * 4 ^ (a + 1)) = 2 ^ (2 * a + b + 2 * c + d + 4) := by
    rw [four_pow_eq_two_pow', ← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
    congr 1; omega
  have g2 : 2 ^ (d + 2) * (2 * 4 ^ c * 3 ^ (a + b)) = 2 ^ (2 * c + d + 3) * 3 ^ (a + b) := by
    rw [four_pow_eq_two_pow']
    have hp : 2 ^ (d + 2) * (2 * 2 ^ (2 * c)) = 2 ^ (2 * c + d + 3) := by
      rw [← Nat.mul_assoc, ← Nat.pow_one (a := 2), ← Nat.pow_add, ← Nat.pow_add]
      congr 1; omega
    calc 2 ^ (d + 2) * (2 * 2 ^ (2 * c) * 3 ^ (a + b))
        = (2 ^ (d + 2) * (2 * 2 ^ (2 * c))) * 3 ^ (a + b) := by ac_rfl
      _ = 2 ^ (2 * c + d + 3) * 3 ^ (a + b) := by rw [hp]
  have g3 : 2 ^ (d + 2) * (2 ^ (b + 1 + 2 * c) * 3 ^ a) = 2 ^ (b + 2 * c + d + 3) * 3 ^ a := by
    rw [← Nat.mul_assoc, ← Nat.pow_add]
    congr 2; omega
  have g4 : 2 ^ (d + 2) * (2 * 3 ^ (a + b + c)) = 2 ^ (d + 3) * 3 ^ (a + b + c) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ (d + 2)) 2, Nat.pow_succ']
    congr 1
    rw [show d + 3 = (d + 1) + 2 by omega, Nat.pow_add, Nat.pow_add]
    omega
  have g5 : 3 * 3 ^ (a + b + c + d) = 3 ^ (a + b + c + d + 1) := by
    rw [Nat.pow_succ, Nat.mul_comm]
  have g6 : 2 ^ (2 * a + b + 2 * c + d + 4) = 4 * 2 ^ (2 * a + b + 2 * c + d + 2) := by
    rw [show 2 * a + b + 2 * c + d + 4 = (2 * a + b + 2 * c + d + 2) + 2 by omega, Nat.pow_add]
    omega
  rw [g1, g2, g3, g4, g5, g6]
  omega


/-- **An integer Balance Point closes the walk:** the Created Seed of the bearer equals the
Starting Seed, `4 * z + 1 = seed`. -/
theorem fourSeg_integer_balance_closes (a b c d seed : Nat) (ha : a ≥ 1) (hb : b ≥ 1)
    (hSeed : seed ≥ 1)
    (hOut : 2 ^ (2 * a + b + 2 * c + d + 2) > 3 ^ (a + b + c + d))
    (hBal : fourSegSlope a b c d * seed + fourSegConstNeg a b c d = fourSegConstPos a b c d)
    (hDvd : 3 ^ a ∣ seed - 1)
    (hDvd2 : 3 ^ b ∣ fourSegNodeAfterFirstGreen a seed + 1)
    (hDvd3 : 3 ^ c ∣ fourSegNodeAfterFirstRed a b seed - 1)
    (hDvd4 : 3 ^ d ∣ fourSegNodeAfterSecondGreen a b c seed + 1) :
    4 * fourSegNodeAfterSecondRed a b c d seed + 1 = seed := by
  have hB := fourSeg_bearer_divisibility a b c d seed ha hb hSeed hOut hBal hDvd hDvd2 hDvd3 hDvd4
  have hClose := fourSeg_H4_close_identity a b c d
  have hs : fourSegSlope a b c d + 3 ^ (a + b + c + d) = 2 ^ (2 * a + b + 2 * c + d + 2) := by
    unfold fourSegSlope; omega
  have hz : fourSegNodeAfterSecondRed a b c d seed + 1 ≥ 1 := by omega
  -- multiply the bearer divisibility by 4
  have m1 := congrArg (fun x => 4 * x) hB
  simp only [Nat.mul_add] at m1
  have e4 : ∀ x, 4 * (2 ^ d * x) = 2 ^ (d + 2) * x := by
    intro x
    rw [← Nat.mul_assoc, Nat.pow_add, Nat.mul_comm (2 ^ d) 4]
  rw [e4, e4] at m1
  -- slope * (4z + 1) + 3 * slope = 4 * slope * (z + 1)
  have hlin : fourSegSlope a b c d * (4 * fourSegNodeAfterSecondRed a b c d seed + 1)
      + 3 * fourSegSlope a b c d
      = 4 * (fourSegSlope a b c d * (fourSegNodeAfterSecondRed a b c d seed + 1)) := by
    have : 4 * fourSegNodeAfterSecondRed a b c d seed + 1 + 3
        = 4 * (fourSegNodeAfterSecondRed a b c d seed + 1) := by omega
    calc fourSegSlope a b c d * (4 * fourSegNodeAfterSecondRed a b c d seed + 1)
          + 3 * fourSegSlope a b c d
        = fourSegSlope a b c d * (4 * fourSegNodeAfterSecondRed a b c d seed + 1 + 3) := by
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_comm 3 (fourSegSlope a b c d)]
      _ = fourSegSlope a b c d * (4 * (fourSegNodeAfterSecondRed a b c d seed + 1)) := by rw [this]
      _ = 4 * (fourSegSlope a b c d * (fourSegNodeAfterSecondRed a b c d seed + 1)) := by
          rw [Nat.mul_left_comm]
  -- slope * seed + constNeg = constPos
  have hslopeSeed : fourSegSlope a b c d * seed + fourSegConstNeg a b c d
      = fourSegConstPos a b c d := hBal
  -- combine
  have hmain : fourSegSlope a b c d * (4 * fourSegNodeAfterSecondRed a b c d seed + 1)
      + fourSegConstNeg a b c d = fourSegConstPos a b c d := by
    have e3 : 3 * fourSegSlope a b c d + 3 * 3 ^ (a + b + c + d)
        = 3 * 2 ^ (2 * a + b + 2 * c + d + 2) := by
      rw [← Nat.mul_add, hs]
    have e5 : ∀ x, 2 ^ (d + 2) * x = 4 * (2 ^ d * x) := by
      intro x
      rw [Nat.pow_add, Nat.mul_assoc, Nat.mul_comm (2 ^ d), Nat.mul_assoc, Nat.mul_comm x]
    rw [e5, e5] at hClose
    omega
  have hpos : 0 < fourSegSlope a b c d := by unfold fourSegSlope; omega
  have : fourSegSlope a b c d * (4 * fourSegNodeAfterSecondRed a b c d seed + 1)
      = fourSegSlope a b c d * seed := by omega
  exact Nat.eq_of_mul_eq_mul_left hpos this


/-- The bearer of a closed integer Balance Point is at least `1` when `d ≥ 1`. -/
theorem fourSeg_bearer_pos (a b c d seed : Nat) (hd : d ≥ 1)
    (_hClose : 4 * fourSegNodeAfterSecondRed a b c d seed + 1 = seed)
    (hPlus : 3 ^ d * (fourSegNodeAfterSecondRed a b c d seed + 1)
      = 2 ^ d * (fourSegNodeAfterSecondGreen a b c seed + 1)) :
    fourSegNodeAfterSecondRed a b c d seed ≥ 1 := by
  rcases Nat.eq_zero_or_pos (fourSegNodeAfterSecondRed a b c d seed) with h0 | hpos
  · exfalso
    rw [h0] at hPlus
    simp only [Nat.zero_add, Nat.mul_one] at hPlus
    have heven : 2 ∣ 3 ^ d := by
      rw [hPlus]
      exact ⟨2 ^ (d - 1) * (fourSegNodeAfterSecondGreen a b c seed + 1), by
        rw [← Nat.mul_assoc, ← Nat.pow_succ']
        congr 2
        omega⟩
    have hodd : ¬ 2 ∣ 3 ^ d := by
      intro h
      have : 3 ^ d % 2 = 1 := Nat.pow_mod 3 d 2 ▸ by simp
      omega
    exact hodd heven
  · exact hpos


/-- The node just before the last red shoot, defined from the bearer by `2 * (zPrev + 1) = 3 * (z + 1)`. -/
def fourSegNodeBeforeLastRed (a b c d seed : Nat) : Nat :=
  3 * (fourSegNodeAfterSecondRed a b c d seed + 1) / 2 - 1

/-- The bearer plus one is even, because `3^d * (z + 1) = 2^d * (w + 1)` and `d ≥ 1`. -/
theorem fourSeg_bearer_plus_even (a b c d seed : Nat) (hd : d ≥ 1)
    (hPlus : 3 ^ d * (fourSegNodeAfterSecondRed a b c d seed + 1)
      = 2 ^ d * (fourSegNodeAfterSecondGreen a b c seed + 1)) :
    2 ∣ fourSegNodeAfterSecondRed a b c d seed + 1 := by
  have heven : 2 ∣ 3 ^ d * (fourSegNodeAfterSecondRed a b c d seed + 1) := by
    rw [hPlus]
    exact ⟨2 ^ (d - 1) * (fourSegNodeAfterSecondGreen a b c seed + 1), by
      rw [← Nat.mul_assoc, ← Nat.pow_succ']
      congr 2
      omega⟩
  have hodd : ¬ 2 ∣ 3 ^ d := by
    intro h
    have hmod : 3 ^ d % 2 = 1 := by
      rw [Nat.pow_mod]
      simp
    omega
  have h3 : 3 ^ d % 2 = 1 := by
    rw [Nat.pow_mod]
    simp
  have hprod : (3 ^ d * (fourSegNodeAfterSecondRed a b c d seed + 1)) % 2 = 0 := by
    rcases heven with ⟨k, hk⟩
    omega
  rw [Nat.mul_mod, h3] at hprod
  simp at hprod
  omega

/-- `2 * (zPrev + 1) = 3 * (z + 1)`. -/
theorem fourSegNodeBeforeLastRed_plus (a b c d seed : Nat) (hd : d ≥ 1)
    (hPlus : 3 ^ d * (fourSegNodeAfterSecondRed a b c d seed + 1)
      = 2 ^ d * (fourSegNodeAfterSecondGreen a b c seed + 1))
    (hz : fourSegNodeAfterSecondRed a b c d seed ≥ 1) :
    2 * (fourSegNodeBeforeLastRed a b c d seed + 1)
      = 3 * (fourSegNodeAfterSecondRed a b c d seed + 1) := by
  unfold fourSegNodeBeforeLastRed
  have heven := fourSeg_bearer_plus_even a b c d seed hd hPlus
  have hdiv : 2 ∣ 3 * (fourSegNodeAfterSecondRed a b c d seed + 1) :=
    Nat.dvd_mul_left_of_dvd heven 3
  have hq : 0 < 3 * (fourSegNodeAfterSecondRed a b c d seed + 1) / 2 := by
    apply Nat.div_pos
    · have := Nat.le_of_dvd (by omega) hdiv
      omega
    · decide
  rw [Nat.sub_add_cancel hq, Nat.mul_div_cancel' hdiv]


/-- The shortened second red run: `3^(d-1) * (zPrev + 1) = 2^(d-1) * (w + 1)`. -/
theorem fourSegNodeBeforeLastRed_run (a b c d seed : Nat) (hd : d ≥ 1)
    (hPlus : 3 ^ d * (fourSegNodeAfterSecondRed a b c d seed + 1)
      = 2 ^ d * (fourSegNodeAfterSecondGreen a b c seed + 1))
    (hz : fourSegNodeAfterSecondRed a b c d seed ≥ 1) :
    3 ^ (d - 1) * (fourSegNodeBeforeLastRed a b c d seed + 1)
      = 2 ^ (d - 1) * (fourSegNodeAfterSecondGreen a b c seed + 1) := by
  have hprev := fourSegNodeBeforeLastRed_plus a b c d seed hd hPlus hz
  have h3 : 3 ^ d = 3 * 3 ^ (d - 1) := by
    rw [← Nat.pow_succ']
    congr 1
    omega
  have h2 : 2 ^ d = 2 * 2 ^ (d - 1) := by
    rw [← Nat.pow_succ']
    congr 1
    omega
  have key : 2 * (3 ^ (d - 1) * (fourSegNodeBeforeLastRed a b c d seed + 1))
      = 2 * (2 ^ (d - 1) * (fourSegNodeAfterSecondGreen a b c seed + 1)) := by
    calc 2 * (3 ^ (d - 1) * (fourSegNodeBeforeLastRed a b c d seed + 1))
        = 3 ^ (d - 1) * (2 * (fourSegNodeBeforeLastRed a b c d seed + 1)) := by
          rw [Nat.mul_left_comm]
      _ = 3 ^ (d - 1) * (3 * (fourSegNodeAfterSecondRed a b c d seed + 1)) := by rw [hprev]
      _ = 3 ^ d * (fourSegNodeAfterSecondRed a b c d seed + 1) := by
          rw [h3, Nat.mul_assoc, Nat.mul_left_comm]
      _ = 2 ^ d * (fourSegNodeAfterSecondGreen a b c seed + 1) := hPlus
      _ = 2 * (2 ^ (d - 1) * (fourSegNodeAfterSecondGreen a b c seed + 1)) := by
          rw [h2, Nat.mul_assoc]
  exact Nat.eq_of_mul_eq_mul_left (by decide) key

/-- The combined last red shoot and Created Seed step: `3 * seed + 1 = 8 * zPrev`. -/
theorem fourSeg_combined_step (a b c d seed : Nat) (hd : d ≥ 1)
    (hPlus : 3 ^ d * (fourSegNodeAfterSecondRed a b c d seed + 1)
      = 2 ^ d * (fourSegNodeAfterSecondGreen a b c seed + 1))
    (hz : fourSegNodeAfterSecondRed a b c d seed ≥ 1)
    (hClose : 4 * fourSegNodeAfterSecondRed a b c d seed + 1 = seed) :
    3 * seed + 1 = 8 * fourSegNodeBeforeLastRed a b c d seed := by
  have hprev := fourSegNodeBeforeLastRed_plus a b c d seed hd hPlus hz
  omega


/-! ## Part 6: Growth along green runs and the combined step, and the red-run lower bound -/

/-- One green shoot does not decrease a positive node: `3 * next + 1 = 4 * start` and
`start ≥ 1` give `start ≤ next`. -/
theorem green_step_nondecreasing {start next : Nat} (hs : start ≥ 1)
    (h : 3 * next + 1 = 4 * start) : start ≤ next := by
  omega

/-- The combined step does not decrease a positive node: `3 * next + 1 = 8 * start` and
`start ≥ 1` give `start ≤ next`. -/
theorem combined_step_nondecreasing {start next : Nat} (hs : start ≥ 1)
    (h : 3 * next + 1 = 8 * start) : start ≤ next := by
  omega

/-- A green run does not decrease a positive node. -/
theorem greenRun_nondecreasing (n : Nat) :
    ∀ start target : Nat, start ≥ 1 →
      followWord (List.replicate n SegmentStep.longStep) start = some target →
      start ≤ target := by
  induction n with
  | zero =>
    intro start target _ h
    simp [followWord] at h
    omega
  | succ n ih =>
    intro start target hs h
    rw [List.replicate_succ] at h
    simp only [followWord] at h
    cases hStep : applyStep SegmentStep.longStep start with
    | none => rw [hStep] at h; simp at h
    | some mid =>
      rw [hStep] at h
      simp only [Option.bind_some] at h
      have hEq := applyStep_exact_equation hStep
      simp only [doublingCost] at hEq
      have hmid : start ≤ mid := green_step_nondecreasing hs hEq
      have hmidPos : mid ≥ 1 := by omega
      exact Nat.le_trans hmid (ih mid target hmidPos h)


/-- **Red-run lower bound.** If a red run of length `p` goes from an odd node `x` to `y`,
with `3^p * (y + 1) = 2^p * (x + 1)`, then `2^(p+1)` divides `y + 1`, hence `y + 1 ≥ 2^(p+1)`. -/
theorem redRun_plus_lower_bound (p x y : Nat) (hx : x % 2 = 1)
    (h : 3 ^ p * (y + 1) = 2 ^ p * (x + 1)) :
    2 ^ (p + 1) ≤ y + 1 := by
  have hxeven : 2 ∣ x + 1 := by omega
  have hdvd : 2 ^ (p + 1) ∣ 3 ^ p * (y + 1) := by
    rw [h, Nat.pow_succ']
    rcases hxeven with ⟨k, hk⟩
    exact ⟨k, by rw [hk]; ac_rfl⟩
  have hcop : Nat.Coprime (2 ^ (p + 1)) (3 ^ p) :=
    Nat.Coprime.pow (p + 1) p (by decide)
  have hy : 2 ^ (p + 1) ∣ y + 1 := hcop.dvd_of_dvd_mul_left hdvd
  exact Nat.le_of_dvd (by omega) hy


/-- The node after the first green run is odd. -/
theorem fourSegNodeAfterFirstGreen_odd (a seed : Nat) (ha : a ≥ 1) :
    fourSegNodeAfterFirstGreen a seed % 2 = 1 := by
  unfold fourSegNodeAfterFirstGreen
  have : 4 ^ a % 2 = 0 := by
    rw [four_pow_eq_two_pow']
    have : 2 ∣ 2 ^ (2 * a) := ⟨2 ^ (2 * a - 1), by
      rw [← Nat.pow_succ']
      congr 1
      omega⟩
    omega
  rw [Nat.add_mod, Nat.mul_mod, this]
  simp

/-- The node after the second green run is odd. -/
theorem fourSegNodeAfterSecondGreen_odd (a b c seed : Nat) (hc : c ≥ 1) :
    fourSegNodeAfterSecondGreen a b c seed % 2 = 1 := by
  unfold fourSegNodeAfterSecondGreen
  have : 4 ^ c % 2 = 0 := by
    rw [four_pow_eq_two_pow']
    have : 2 ∣ 2 ^ (2 * c) := ⟨2 ^ (2 * c - 1), by
      rw [← Nat.pow_succ']
      congr 1
      omega⟩
    omega
  rw [Nat.add_mod, Nat.mul_mod, this]
  simp

/-- The node after the first red run is odd when `b ≥ 1`. -/
theorem fourSegNodeAfterFirstRed_odd (a b seed : Nat) (hb : b ≥ 1)
    (h : 3 ^ b ∣ fourSegNodeAfterFirstGreen a seed + 1) :
    fourSegNodeAfterFirstRed a b seed % 2 = 1 := by
  have hv := fourSegNodeAfterFirstRed_pos a b seed hb h
  have hplus := fourSegNodeAfterFirstRed_plus a b seed h
  -- `2^b * (u+1)` is even, so `3^b * (v+1)` is even, so `v+1` is even
  have heven : (fourSegNodeAfterFirstRed a b seed + 1) % 2 = 0 := by
    have hleft : (3 ^ b * (fourSegNodeAfterFirstRed a b seed + 1)) % 2 = 0 := by
      rw [hplus]
      have : 2 ∣ 2 ^ b * (fourSegNodeAfterFirstGreen a seed + 1) := by
        exact ⟨2 ^ (b - 1) * (fourSegNodeAfterFirstGreen a seed + 1), by
          rw [← Nat.mul_assoc, ← Nat.pow_succ']
          congr 2
          omega⟩
      omega
    have h3 : 3 ^ b % 2 = 1 := by rw [Nat.pow_mod]; simp
    rw [Nat.mul_mod, h3] at hleft
    simp at hleft
    omega
  omega


/-- From `3^n * (t - 1) = 4^n * (s - 1)` with `n ≥ 1` and `s ≥ 1`, `t ≥ 1`, the green run
does not decrease: `s ≤ t`. -/
theorem green_power_nondecreasing (n s t : Nat) (_hn : n ≥ 1) (hs : s ≥ 1) (ht : t ≥ 1)
    (h : 3 ^ n * (t - 1) = 4 ^ n * (s - 1)) : s ≤ t := by
  by_cases hs1 : s = 1
  · subst hs1
    simp at h
    omega
  · have hs2 : s ≥ 2 := by omega
    have hpow : 3 ^ n ≤ 4 ^ n := Nat.pow_le_pow_left (by decide) n
    have hpos : 0 < s - 1 := by omega
    have hmul : 3 ^ n * (s - 1) ≤ 4 ^ n * (s - 1) := Nat.mul_le_mul_right _ hpow
    have : 3 ^ n * (s - 1) ≤ 3 ^ n * (t - 1) := by rw [h]; exact hmul
    have h3 : 0 < 3 ^ n := Nat.pow_pos (by decide)
    have := Nat.le_of_mul_le_mul_left this h3
    omega

/-- The first green run does not decrease the Starting Seed when the Starting Seed is at least 1. -/
theorem fourSeg_first_green_nondecreasing (a seed : Nat) (ha : a ≥ 1) (hs : seed ≥ 1)
    (h : 3 ^ a ∣ seed - 1) :
    seed ≤ fourSegNodeAfterFirstGreen a seed := by
  have hu : fourSegNodeAfterFirstGreen a seed ≥ 1 := by
    unfold fourSegNodeAfterFirstGreen; omega
  exact green_power_nondecreasing a seed _ ha hs hu (fourSegNodeAfterFirstGreen_eq a seed h)

/-- The second green run does not decrease the node after the first red run. -/
theorem fourSeg_second_green_nondecreasing (a b c seed : Nat) (hc : c ≥ 1)
    (hv : fourSegNodeAfterFirstRed a b seed ≥ 1)
    (h : 3 ^ c ∣ fourSegNodeAfterFirstRed a b seed - 1) :
    fourSegNodeAfterFirstRed a b seed ≤ fourSegNodeAfterSecondGreen a b c seed := by
  have hw : fourSegNodeAfterSecondGreen a b c seed ≥ 1 := by
    unfold fourSegNodeAfterSecondGreen; omega
  exact green_power_nondecreasing c _ _ hc hv hw (fourSegNodeAfterSecondGreen_minus a b c seed h)


/-- Red runs do not increase the node: from `3^q * (end + 1) = 2^q * (start + 1)`, `end ≤ start`. -/
theorem red_power_nonincreasing (q start finish : Nat)
    (h : 3 ^ q * (finish + 1) = 2 ^ q * (start + 1)) : finish ≤ start := by
  have hpow : 2 ^ q ≤ 3 ^ q := Nat.pow_le_pow_left (by decide) q
  have : 2 ^ q * (finish + 1) ≤ 3 ^ q * (finish + 1) := Nat.mul_le_mul_right _ hpow
  rw [h] at this
  have h2 : 0 < 2 ^ q := Nat.pow_pos (by decide)
  have := Nat.le_of_mul_le_mul_left this h2
  omega

/-- **Lower bound from the two red runs.**
`p` is the longer red-run length and `q` the shorter. `y` ends the longer run and
`shortEnd` ends the shorter run, reached from a node `shortStart ≥ y` by `q` red shoots.
Then `(min y shortEnd + 1) * 3^q ≥ 2^(p+q+1)`. -/
theorem two_red_runs_lower_bound (p q y shortStart shortEnd : Nat)
    (hy : 2 ^ (p + 1) ≤ y + 1)
    (hstart : y ≤ shortStart)
    (hrun : 3 ^ q * (shortEnd + 1) = 2 ^ q * (shortStart + 1)) :
    (min y shortEnd + 1) * 3 ^ q ≥ 2 ^ (p + q + 1) := by
  by_cases hle : y ≤ shortEnd
  · have hmin : min y shortEnd = y := Nat.min_eq_left hle
    rw [hmin]
    have h3 : 2 ^ q ≤ 3 ^ q := Nat.pow_le_pow_left (by decide) q
    calc 2 ^ (p + q + 1) = 2 ^ (p + 1) * 2 ^ q := by
          rw [← Nat.pow_add]; congr 1; omega
      _ ≤ (y + 1) * 2 ^ q := Nat.mul_le_mul_right _ hy
      _ ≤ (y + 1) * 3 ^ q := Nat.mul_le_mul_left _ h3
  · have hlt : shortEnd ≤ y := by omega
    have hmin : min y shortEnd = shortEnd := Nat.min_eq_right hlt
    rw [hmin]
    calc 2 ^ (p + q + 1) = 2 ^ q * 2 ^ (p + 1) := by
          rw [← Nat.pow_add]; congr 1; omega
      _ ≤ 2 ^ q * (y + 1) := Nat.mul_le_mul_left _ hy
      _ ≤ 2 ^ q * (shortStart + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = 3 ^ q * (shortEnd + 1) := hrun.symm
      _ = (shortEnd + 1) * 3 ^ q := Nat.mul_comm _ _


/-- Strengthening the two-run bound by the longer length:
`(U + 1) * 3^p ≥ 2^(2p+1)` when `q ≤ p`. -/
theorem two_red_runs_lower_bound_long (p q U y shortStart shortEnd : Nat)
    (hqp : q ≤ p)
    (hU : U = min y shortEnd)
    (hy : 2 ^ (p + 1) ≤ y + 1)
    (hstart : y ≤ shortStart)
    (hrun : 3 ^ q * (shortEnd + 1) = 2 ^ q * (shortStart + 1)) :
    (U + 1) * 3 ^ p ≥ 2 ^ (2 * p + 1) := by
  have hbase := two_red_runs_lower_bound p q y shortStart shortEnd hy hstart hrun
  rw [← hU] at hbase
  have hsplit : 3 ^ p = 3 ^ q * 3 ^ (p - q) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have h23 : 2 ^ (p - q) ≤ 3 ^ (p - q) := Nat.pow_le_pow_left (by decide) _
  calc 2 ^ (2 * p + 1) = 2 ^ (p + q + 1) * 2 ^ (p - q) := by
        rw [← Nat.pow_add]; congr 1; omega
    _ ≤ ((U + 1) * 3 ^ q) * 2 ^ (p - q) := Nat.mul_le_mul_right _ hbase
    _ ≤ ((U + 1) * 3 ^ q) * 3 ^ (p - q) := Nat.mul_le_mul_left _ h23
    _ = (U + 1) * 3 ^ p := by rw [hsplit, Nat.mul_assoc]

/-- `(k + 1)^r * (k - r) ≤ k^(r+1)` for `k ≥ r`. -/
theorem succ_pow_mul_sub_le (r : Nat) :
    ∀ k : Nat, r ≤ k → (k + 1) ^ r * (k - r) ≤ k ^ (r + 1) := by
  induction r with
  | zero =>
    intro k _
    simp
  | succ r ih =>
    intro k hk
    have ihk := ih k (by omega)
    have hstep : (k + 1) * (k - (r + 1)) ≤ k * (k - r) := by
      have h1 : k - (r + 1) + 1 = k - r := by omega
      have : (k + 1) * (k - (r + 1)) = k * (k - (r + 1)) + (k - (r + 1)) := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [this]
      have h2 : k * (k - r) = k * (k - (r + 1)) + k := by
        rw [← h1, Nat.mul_add, Nat.mul_one]
      rw [h2]
      omega
    calc (k + 1) ^ (r + 1) * (k - (r + 1))
        = (k + 1) ^ r * ((k + 1) * (k - (r + 1))) := by
          rw [Nat.pow_succ]
          ac_rfl
      _ ≤ (k + 1) ^ r * (k * (k - r)) := Nat.mul_le_mul_left _ hstep
      _ = ((k + 1) ^ r * (k - r)) * k := by ac_rfl
      _ ≤ k ^ (r + 1) * k := Nat.mul_le_mul_right _ ihk
      _ = k ^ (r + 1 + 1) := by rw [← Nat.pow_succ]

/-- For `k ≥ 2r`, `(k + 1)^r ≤ 2 * k^r`. -/
theorem succ_pow_le_two_mul (r k : Nat) (hk : 2 * r ≤ k) (hkpos : 0 < k) :
    (k + 1) ^ r ≤ 2 * k ^ r := by
  have h := succ_pow_mul_sub_le r k (by omega)
  have hhalf : k ≤ 2 * (k - r) := by omega
  have hmul : (k + 1) ^ r * k ≤ (k + 1) ^ r * (2 * (k - r)) := Nat.mul_le_mul_left _ hhalf
  have h2 : (k + 1) ^ r * (2 * (k - r)) = 2 * ((k + 1) ^ r * (k - r)) := by ac_rfl
  have h3 : 2 * ((k + 1) ^ r * (k - r)) ≤ 2 * k ^ (r + 1) := Nat.mul_le_mul_left _ h
  have h4 : 2 * k ^ (r + 1) = (2 * k ^ r) * k := by rw [Nat.pow_succ]; ac_rfl
  have : (k + 1) ^ r * k ≤ (2 * k ^ r) * k := by
    calc (k + 1) ^ r * k ≤ (k + 1) ^ r * (2 * (k - r)) := hmul
      _ = 2 * ((k + 1) ^ r * (k - r)) := h2
      _ ≤ 2 * k ^ (r + 1) := h3
      _ = (2 * k ^ r) * k := h4
  exact Nat.le_of_mul_le_mul_right this hkpos


set_option exponentiation.threshold 5000
set_option maxRecDepth 100000

/-- Base comparison at `p = 1000`. -/
theorem power_gap_base :
    500 ^ 10 * (5 * 1000) ^ 143 * (3 ^ 10) ^ 1000 ≤ (2 ^ 20) ^ 1000 := by
  decide

/-- **Exponential comparison:** for every `p ≥ 1000`,
`500^10 * (5p)^143 * (3^10)^p ≤ (2^20)^p`. -/
theorem power_gap_of_large (p : Nat) (hp : 1000 ≤ p) :
    500 ^ 10 * (5 * p) ^ 143 * (3 ^ 10) ^ p ≤ (2 ^ 20) ^ p := by
  induction p with
  | zero => omega
  | succ p ih =>
    by_cases hbase : p + 1 = 1000
    · rw [hbase]
      exact power_gap_base
    · have hp' : 1000 ≤ p := by omega
      have ihp := ih hp'
      have hgrow : (p + 1) ^ 143 ≤ 2 * p ^ 143 :=
        succ_pow_le_two_mul 143 p (by omega) (by omega)
      have hconst : 2 * (3 ^ 10) ≤ 2 ^ 20 := by decide
      calc 500 ^ 10 * (5 * (p + 1)) ^ 143 * (3 ^ 10) ^ (p + 1)
          = 500 ^ 10 * (5 ^ 143 * (p + 1) ^ 143) * ((3 ^ 10) ^ p * 3 ^ 10) := by
            rw [Nat.mul_pow, Nat.pow_succ (n := 3 ^ 10)]
        _ ≤ 500 ^ 10 * (5 ^ 143 * (2 * p ^ 143)) * ((3 ^ 10) ^ p * 3 ^ 10) := by
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hgrow))
        _ = (500 ^ 10 * (5 * p) ^ 143 * (3 ^ 10) ^ p) * (2 * 3 ^ 10) := by
            rw [Nat.mul_pow]
            ac_rfl
        _ ≤ (2 ^ 20) ^ p * (2 * 3 ^ 10) := Nat.mul_le_mul_right _ ihp
        _ ≤ (2 ^ 20) ^ p * 2 ^ 20 := Nat.mul_le_mul_left _ hconst
        _ = (2 ^ 20) ^ (p + 1) := by rw [← Nat.pow_succ]


/-- If `n > 10^8` and `5 * p > n`, then `p ≥ 1000` and `n ≤ 5 * p`, so the exponential
comparison applies with `n` in place of `5p`. -/
theorem power_gap_for_odd_count (n p : Nat) (hn : n > 100000000) (hp : n < 5 * p) :
    500 ^ 10 * n ^ 143 * 3 ^ (10 * p) ≤ 2 ^ (20 * p) := by
  have hpbig : 1000 ≤ p := by omega
  have hgap := power_gap_of_large p hpbig
  have hnle : n ≤ 5 * p := by omega
  have hpow : n ^ 143 ≤ (5 * p) ^ 143 := Nat.pow_le_pow_left hnle 143
  have h2 : (2 ^ 20) ^ p = 2 ^ (20 * p) := by rw [← Nat.pow_mul]
  have h3 : (3 ^ 10) ^ p = 3 ^ (10 * p) := by rw [← Nat.pow_mul]
  calc 500 ^ 10 * n ^ 143 * 3 ^ (10 * p)
      ≤ 500 ^ 10 * (5 * p) ^ 143 * 3 ^ (10 * p) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)
    _ = 500 ^ 10 * (5 * p) ^ 143 * (3 ^ 10) ^ p := by rw [h3]
    _ ≤ (2 ^ 20) ^ p := hgap
    _ = 2 ^ (20 * p) := h2


/-- **Numerical contradiction.** A least odd term `U ≥ 1` that satisfies both the red-run lower
bound `(U + 1) * 3^p ≥ 2^(2p+1)` and the published upper bound `U^10 < 500^10 * n^143`
cannot exist when `n > 10^8` and `5p > n`. -/
theorem fourSeg_bound_contradiction (n p U : Nat) (hU : U ≥ 1)
    (hlow : (U + 1) * 3 ^ p ≥ 2 ^ (2 * p + 1))
    (hupp : U ^ 10 < 500 ^ 10 * n ^ 143)
    (hn : n > 100000000) (hp : n < 5 * p) : False := by
  have hgap := power_gap_for_odd_count n p hn hp
  have hU2 : U + 1 ≤ 2 * U := by omega
  have hlow2 : 2 * U * 3 ^ p ≥ 2 ^ (2 * p + 1) := by
    calc 2 ^ (2 * p + 1) ≤ (U + 1) * 3 ^ p := hlow
      _ ≤ (2 * U) * 3 ^ p := Nat.mul_le_mul_right _ hU2
      _ = 2 * U * 3 ^ p := rfl
  have hpow : 2 ^ (2 * p + 1) = 2 * 2 ^ (2 * p) := by
    rw [Nat.pow_succ, Nat.mul_comm]
  have hlow3 : U * 3 ^ p ≥ 2 ^ (2 * p) := by
    rw [hpow] at hlow2
    have : 2 * (U * 3 ^ p) ≥ 2 * 2 ^ (2 * p) := by
      rw [← Nat.mul_assoc]
      exact hlow2
    omega
  have h10 : (U * 3 ^ p) ^ 10 ≥ (2 ^ (2 * p)) ^ 10 := Nat.pow_le_pow_left hlow3 10
  have e1 : (2 ^ (2 * p)) ^ 10 = 2 ^ (20 * p) := by
    rw [← Nat.pow_mul]
    congr 1
    omega
  have e2 : (U * 3 ^ p) ^ 10 = U ^ 10 * 3 ^ (10 * p) := by
    rw [Nat.mul_pow, ← Nat.pow_mul]
    congr 2
    omega
  have hlt : U ^ 10 * 3 ^ (10 * p) < 500 ^ 10 * n ^ 143 * 3 ^ (10 * p) :=
    Nat.mul_lt_mul_of_pos_right hupp (Nat.pow_pos (by decide))
  rw [e1] at h10
  rw [e2] at h10
  omega


/-- The two red-run lengths add up to `b + d - 1 = 2n + 1 - m`. -/
theorem fourSeg_red_run_lengths (a b c d : Nat) (hd : d ≥ 1) :
    b + (d - 1) + (2 * a + b + 2 * c + d + 2) = 2 * (a + b + c + d) + 1 := by
  omega

/-- If the halving count satisfies `5 * m < 8 * n`, the longer red run satisfies `5 * p > n`. -/
theorem fourSeg_longer_red_run_large (a b c d p q : Nat) (hd : d ≥ 1)
    (hpq : p + q = b + (d - 1)) (hqp : q ≤ p)
    (hm : 5 * (2 * a + b + 2 * c + d + 2) < 8 * (a + b + c + d)) :
    a + b + c + d < 5 * p := by
  have hsum := fourSeg_red_run_lengths a b c d hd
  omega


/-- The node before the last red shoot is at least `1`. -/
theorem fourSegNodeBeforeLastRed_pos (a b c d seed : Nat) (hd : d ≥ 1)
    (hPlus : 3 ^ d * (fourSegNodeAfterSecondRed a b c d seed + 1)
      = 2 ^ d * (fourSegNodeAfterSecondGreen a b c seed + 1))
    (hz : fourSegNodeAfterSecondRed a b c d seed ≥ 1) :
    fourSegNodeBeforeLastRed a b c d seed ≥ 1 := by
  have h := fourSegNodeBeforeLastRed_plus a b c d seed hd hPlus hz
  omega

/-- All four divisibility facts of an integer Balance Point, collected. -/
theorem fourSeg_all_nodes_integral (a b c d seed : Nat) (ha : a ≥ 1) (hb : b ≥ 1)
    (hSeed : seed ≥ 1)
    (hOut : 2 ^ (2 * a + b + 2 * c + d + 2) > 3 ^ (a + b + c + d))
    (hBal : fourSegSlope a b c d * seed + fourSegConstNeg a b c d = fourSegConstPos a b c d) :
    3 ^ a ∣ seed - 1 ∧
    3 ^ b ∣ fourSegNodeAfterFirstGreen a seed + 1 ∧
    3 ^ c ∣ fourSegNodeAfterFirstRed a b seed - 1 ∧
    3 ^ d ∣ fourSegNodeAfterSecondGreen a b c seed + 1 := by
  have h1 := fourSeg_first_green_dvd a b c d seed ha hSeed hOut hBal
  have h2 := fourSeg_first_red_dvd a b c d seed ha hSeed hOut hBal h1
  have h3 := fourSeg_second_green_dvd a b c d seed ha hb hSeed hOut hBal h1 h2
  have h4 := fourSeg_second_red_dvd a b c d seed ha hb hSeed hOut hBal h1 h2 h3
  exact ⟨h1, h2, h3, h4⟩


/-! ## Part 7: Published bounds and the complete sealing theorem -/

/-- Published bounds of Simons and de Weger, Acta Arithmetica 117 (2005), updated version 1.44 (31 August 2010).

Applied to the closed return of odd terms produced by a positive integer Balance Point of the
four-segment green-start stand, with
* `oddCount = a + b + c + d`, the number of odd terms,
* `halvingCount = 2a + b + 2c + d + 2`, the number of halvings,
* `leastOdd = min v zPrev`, the smallest odd term, where `v` ends the first red run and
  `zPrev` ends the shortened second red run.

The three bounds are the integer forms of
* Corollary 2: `oddCount > 9.0240 * 10^8`, weakened here to `oddCount > 10^8`;
* Lemma 8: `halvingCount < 1.000001 * ratio * oddCount < 1.6 * oddCount`, where `ratio` is the continued-fraction ratio used in that paper,, written `5 * halvingCount < 8 * oddCount`;
* Corollary 13: `leastOdd < oddCount * exp (13.3 * (0.46057 + ln oddCount)) < 500 * oddCount^14.3`,
  written `leastOdd^10 < 500^10 * oddCount^143`.

The bounds use the published computational verification up to `5 * 2^60` and Rhin's
estimate for linear forms in logarithms. They are passed as an explicit hypothesis, not declared
as an axiom. -/
def SimonsDeWegerBounds : Prop :=
  ∀ a b c d seed : Nat,
    a ≥ 1 → b ≥ 1 → c ≥ 1 → d ≥ 1 → seed ≥ 1 →
    2 ^ (2 * a + b + 2 * c + d + 2) > 3 ^ (a + b + c + d) →
    fourSegSlope a b c d * seed + fourSegConstNeg a b c d = fourSegConstPos a b c d →
    a + b + c + d > 100000000 ∧
    5 * (2 * a + b + 2 * c + d + 2) < 8 * (a + b + c + d) ∧
    (min (fourSegNodeAfterFirstRed a b seed)
        (fourSegNodeBeforeLastRed a b c d seed)) ^ 10
      < 500 ^ 10 * (a + b + c + d) ^ 143


/-- **The least odd term is forced up by the longer red run.** -/
theorem fourSeg_leastOdd_lower_bound (a b c d seed : Nat)
    (ha : a ≥ 1) (hb : b ≥ 1) (hc : c ≥ 1) (hd : d ≥ 1)
    (hSeed : seed ≥ 1)
    (hOut : 2 ^ (2 * a + b + 2 * c + d + 2) > 3 ^ (a + b + c + d))
    (hBal : fourSegSlope a b c d * seed + fourSegConstNeg a b c d = fourSegConstPos a b c d) :
    ∃ p q,
      p + q = b + (d - 1) ∧ q ≤ p ∧
      (min (fourSegNodeAfterFirstRed a b seed) (fourSegNodeBeforeLastRed a b c d seed) + 1)
          * 3 ^ p ≥ 2 ^ (2 * p + 1) ∧
      min (fourSegNodeAfterFirstRed a b seed) (fourSegNodeBeforeLastRed a b c d seed) ≥ 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := fourSeg_all_nodes_integral a b c d seed ha hb hSeed hOut hBal
  have hClose := fourSeg_integer_balance_closes a b c d seed ha hb hSeed hOut hBal h1 h2 h3 h4
  have hzPlus := fourSegNodeAfterSecondRed_plus a b c d seed h4
  have hz := fourSeg_bearer_pos a b c d seed hd hClose hzPlus
  have hzp := fourSegNodeBeforeLastRed_pos a b c d seed hd hzPlus hz
  have hv := fourSegNodeAfterFirstRed_pos a b seed hb h2
  have huOdd := fourSegNodeAfterFirstGreen_odd a seed ha
  have hwOdd := fourSegNodeAfterSecondGreen_odd a b c seed hc
  have hred1 := fourSegNodeAfterFirstRed_plus a b seed h2
  have hred2 := fourSegNodeBeforeLastRed_run a b c d seed hd hzPlus hz
  have hgreen1 := fourSeg_first_green_nondecreasing a seed ha hSeed h1
  have hgreen2 := fourSeg_second_green_nondecreasing a b c seed hc hv h3
  have hcomb := fourSeg_combined_step a b c d seed hd hzPlus hz hClose
  have hseedPrev : fourSegNodeBeforeLastRed a b c d seed ≤ seed :=
    combined_step_nondecreasing hzp hcomb
  have huPrev : fourSegNodeBeforeLastRed a b c d seed ≤ fourSegNodeAfterFirstGreen a seed :=
    Nat.le_trans hseedPrev hgreen1
  by_cases hcase : d - 1 ≤ b
  · -- the first red run is the longer one
    refine ⟨b, d - 1, by omega, hcase, ?_, ?_⟩
    · have hy : 2 ^ (b + 1) ≤ fourSegNodeAfterFirstRed a b seed + 1 :=
        redRun_plus_lower_bound b _ _ huOdd hred1
      exact two_red_runs_lower_bound_long b (d - 1) _ _ _ _ hcase rfl hy hgreen2 hred2
    · have := Nat.min_le_left (fourSegNodeAfterFirstRed a b seed)
        (fourSegNodeBeforeLastRed a b c d seed)
      omega
  · -- the shortened second red run is the longer one
    have hcase' : b ≤ d - 1 := by omega
    refine ⟨d - 1, b, by omega, hcase', ?_, ?_⟩
    · have hy : 2 ^ ((d - 1) + 1) ≤ fourSegNodeBeforeLastRed a b c d seed + 1 :=
        redRun_plus_lower_bound (d - 1) _ _ hwOdd hred2
      have hmin : min (fourSegNodeAfterFirstRed a b seed) (fourSegNodeBeforeLastRed a b c d seed)
          = min (fourSegNodeBeforeLastRed a b c d seed) (fourSegNodeAfterFirstRed a b seed) :=
        Nat.min_comm _ _
      rw [hmin]
      exact two_red_runs_lower_bound_long (d - 1) b _ _ _ _ hcase' rfl hy huPrev hred1
    · have := Nat.min_le_left (fourSegNodeAfterFirstRed a b seed)
        (fourSegNodeBeforeLastRed a b c d seed)
      omega


/-- **No positive Starting Seed sits on the Balance Point** of an outgrowing four-segment
green-start stand with `a, b, c, d ≥ 1`, assuming the published bounds of Simons and de Weger. -/
theorem fourSeg_balance_never_positive_int_of_simons_de_weger
    (hSdW : SimonsDeWegerBounds)
    (a b c d seed : Nat) (ha : a ≥ 1) (hb : b ≥ 1) (hc : c ≥ 1) (hd : d ≥ 1) (hSeed : seed ≥ 1)
    (hOut : 2 ^ (2 * a + b + 2 * c + d + 2) > 3 ^ (a + b + c + d)) :
    fourSegSlope a b c d * seed + fourSegConstNeg a b c d ≠ fourSegConstPos a b c d := by
  intro hBal
  obtain ⟨hn, hm, hupp⟩ := hSdW a b c d seed ha hb hc hd hSeed hOut hBal
  obtain ⟨p, q, hpq, hqp, hlow, hU⟩ :=
    fourSeg_leastOdd_lower_bound a b c d seed ha hb hc hd hSeed hOut hBal
  have hp := fourSeg_longer_red_run_large a b c d p q hd hpq hqp hm
  exact fourSeg_bound_contradiction (a + b + c + d) p
    (min (fourSegNodeAfterFirstRed a b seed) (fourSegNodeBeforeLastRed a b c d seed))
    hU hlow hupp hn hp

/-- **The Balance Point of the four-segment green-start stand is never a positive integer**,
for all `a, b, c, d ≥ 1`, assuming the published bounds of Simons and de Weger.
In a shrinking column the Balance Point equation has no positive solution because the Balance
Point numerator is positive; in an outgrowing column the integer Balance Point would force the
red-run lower bound above the published upper bound. -/
theorem fourSeg_complete_stand_balance_never_positive_int_of_simons_de_weger
    (hSdW : SimonsDeWegerBounds)
    (a b c d seed : Nat) (ha : a ≥ 1) (hb : b ≥ 1) (hc : c ≥ 1) (hd : d ≥ 1) (hSeed : seed ≥ 1) :
    (2 ^ (2 * a + b + 2 * c + d + 2) > 3 ^ (a + b + c + d) →
      fourSegSlope a b c d * seed + fourSegConstNeg a b c d ≠ fourSegConstPos a b c d) ∧
    (2 ^ (2 * a + b + 2 * c + d + 2) ≤ 3 ^ (a + b + c + d) →
      fourSegConstPos a b c d + seed * (3 ^ (a + b + c + d) - 2 ^ (2 * a + b + 2 * c + d + 2))
        ≠ fourSegConstNeg a b c d) := by
  constructor
  · intro hOut
    exact fourSeg_balance_never_positive_int_of_simons_de_weger hSdW a b c d seed ha hb hc hd hSeed hOut
  · intro hShrink
    exact fourSeg_shrinking_balance_never_positive_int a b c d seed ha hb hc hSeed hShrink

/-- **Master sealing theorem** (assuming the published bounds of Simons and de Weger):
every four-segment green-start vine-tip scion candidate `G_a R_b G_c R_d` with `a, b, c, d ≥ 1`
is sealed, for every Starting Seed, whether the column is shrinking or outgrowing. -/
theorem fourSeg_complete_stand_sealed_of_simons_de_weger
    (hSdW : SimonsDeWegerBounds)
    (a b c d seed : Nat) (ha : a ≥ 1) (hb : b ≥ 1) (hc : c ≥ 1) (hd : d ≥ 1) :
    ¬ selfGrafting (fourSegWord a b c d) seed (a + b + c + d) := by
  by_cases hShrink : 2 ^ (2 * a + b + 2 * c + d + 2) ≤ 3 ^ (a + b + c + d)
  · exact fourSeg_shrinking_sealed a b c d seed hShrink
  · have hOut : 2 ^ (2 * a + b + 2 * c + d + 2) > 3 ^ (a + b + c + d) := by omega
    apply fourSeg_sealed_of_createdSeed_ne a b c d seed
    intro bearer hWalk hEq
    have hBal := (fourSeg_outgrowing_createdSeed_eq_iff a b c d seed bearer hOut hWalk).mp hEq
    have hSeed : seed ≥ 1 := by
      rcases Nat.eq_zero_or_pos seed with h0 | hpos
      · subst h0
        simp only [Nat.mul_zero, Nat.zero_add] at hBal
        have := fourSeg_balanceNum_pos a b c d ha hb hc
        omega
      · exact hpos
    exact fourSeg_balance_never_positive_int_of_simons_de_weger hSdW a b c d seed ha hb hc hd hSeed
      hOut hBal

#print axioms fourSeg_balance_never_positive_int_of_simons_de_weger
#print axioms fourSeg_complete_stand_balance_never_positive_int_of_simons_de_weger
#print axioms fourSeg_complete_stand_sealed_of_simons_de_weger

end LeanStructural
