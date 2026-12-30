import InverseRowsAndSymmetry
import LimbWords

/-!
# SameShapePlantingDistances

Pure Nat formalization (0 sorry, standard axioms only).

Planting links inside one exact limb shape, and the index distance between a
limb and the limb planted by its eligible bearer position.

* Following one fixed shoot word multiplies differences by
  `2 ^ (red shoots + 2 * green shoots) / 3 ^ (number of shoots)`.
  Planting multiplies by 4 once more, so the index map of a same-shape
  planting has slope `2 ^ (r + 2 * g + 2) / 3 ^ (r + g)`, where `r` and `g`
  count the shoots from the seed down to the eligible bearer.
* Along a chain of same-shape plantings, consecutive index distances are
  multiplied by that slope. The additive constants cancel in the differences.
* The slope is never 1, because a power of two is never a power of three.
  Hence a closed walk of same-shape plantings forces every index distance to
  be zero, so every limb on it plants itself. No closed walk through two or
  more distinct limbs of one exact shape exists.
* Each successful repetition removes `r + g` factors of three from the index
  distance, so a forward chain whose distances are nonzero is finite.
* Worked stand `R R G R`: the collar of limb `i` plants limb `j` exactly when
  `9 * j = 16 * i + 2`. The chain `208 -> 370 -> 658 -> 1170` has index
  distances `162 = 2 * 3 ^ 4`, `288 = 2 ^ 5 * 3 ^ 2`, `512 = 2 ^ 9`, each
  `16/9` of the previous.
-/

namespace LeanStructural

/-! ## Differences along one fixed shoot word -/

theorem shortShoot_some_exact {x y : Nat} (h : shortShoot x = some y) :
    3 * y + 1 = 2 * x := by
  unfold shortShoot at h
  split at h
  · rename_i hc
    injection h with h
    subst h
    unfold shortShootRaw
    omega
  · cases h

theorem longShoot_some_exact {x y : Nat} (h : longShoot x = some y) :
    3 * y + 1 = 4 * x := by
  unfold longShoot at h
  split at h
  · rename_i hc
    injection h with h
    subst h
    unfold longShootRaw
    omega
  · cases h

/-- One shoot step scales differences. -/
theorem applyStep_difference {step : SegmentStep} {x x' z z' : Nat}
    (h : applyStep step x = some z) (h' : applyStep step x' = some z') :
    3 * z + 2 ^ doublingCost step * x' = 3 * z' + 2 ^ doublingCost step * x := by
  cases step with
  | shortStep =>
    simp only [applyStep] at h h'
    have e1 := shortShoot_some_exact h
    have e2 := shortShoot_some_exact h'
    simp only [doublingCost, Nat.pow_one]
    omega
  | longStep =>
    simp only [applyStep] at h h'
    have e1 := longShoot_some_exact h
    have e2 := longShoot_some_exact h'
    simp only [doublingCost]
    have h4 : 2 ^ 2 = 4 := by decide
    rw [h4]
    omega

/-- Two nodes that follow the same shoot word keep their difference scaled by
    `2 ^ (total doublings) / 3 ^ (number of shoots)`, written without division. -/
theorem followWord_difference (word : LimbWord) :
    ∀ {x x' y y' : Nat}, followWord word x = some y → followWord word x' = some y' →
      3 ^ word.length * y + 2 ^ totalDoublings word * x' =
        3 ^ word.length * y' + 2 ^ totalDoublings word * x := by
  induction word with
  | nil =>
    intro x x' y y' h h'
    simp only [followWord] at h h'
    injection h with h
    injection h' with h'
    subst h; subst h'
    simp [totalDoublings]
    omega
  | cons step rest ih =>
    intro x x' y y' h h'
    simp only [followWord] at h h'
    cases hs : applyStep step x with
    | none => rw [hs] at h; cases h
    | some z =>
      cases hs' : applyStep step x' with
      | none => rw [hs'] at h'; cases h'
      | some z' =>
        rw [hs] at h
        rw [hs'] at h'
        simp only [Option.bind] at h h'
        have ihz := ih h h'
        have hstep := applyStep_difference hs hs'
        have m1 := congrArg (fun t => 3 * t) ihz
        have m2 := congrArg (fun t => 2 ^ totalDoublings rest * t) hstep
        simp only [Nat.mul_add] at m1 m2
        have e1 : 3 * (3 ^ rest.length * y) = 3 ^ rest.length * 3 * y := by ac_rfl
        have e2 : 3 * (3 ^ rest.length * y') = 3 ^ rest.length * 3 * y' := by ac_rfl
        have e3 : 3 * (2 ^ totalDoublings rest * z') = 2 ^ totalDoublings rest * (3 * z') := by ac_rfl
        have e4 : 3 * (2 ^ totalDoublings rest * z) = 2 ^ totalDoublings rest * (3 * z) := by ac_rfl
        have e5 : 2 ^ totalDoublings rest * (2 ^ doublingCost step * x') =
            2 ^ doublingCost step * 2 ^ totalDoublings rest * x' := by ac_rfl
        have e6 : 2 ^ totalDoublings rest * (2 ^ doublingCost step * x) =
            2 ^ doublingCost step * 2 ^ totalDoublings rest * x := by ac_rfl
        simp only [List.length_cons, totalDoublings, Nat.pow_succ, Nat.pow_add]
        omega

/-- Number of short shoots in a word. -/
def shortShootCountOfWord : LimbWord → Nat
  | [] => 0
  | SegmentStep.shortStep :: rest => shortShootCountOfWord rest + 1
  | SegmentStep.longStep :: rest => shortShootCountOfWord rest

/-- Number of long shoots in a word. -/
def longShootCountOfWord : LimbWord → Nat
  | [] => 0
  | SegmentStep.shortStep :: rest => longShootCountOfWord rest
  | SegmentStep.longStep :: rest => longShootCountOfWord rest + 1

theorem totalDoublings_eq_counts (word : LimbWord) :
    totalDoublings word = shortShootCountOfWord word + 2 * longShootCountOfWord word := by
  induction word with
  | nil => rfl
  | cons step rest ih =>
    cases step with
    | shortStep =>
      simp only [totalDoublings, doublingCost, shortShootCountOfWord, longShootCountOfWord]
      omega
    | longStep =>
      simp only [totalDoublings, doublingCost, shortShootCountOfWord, longShootCountOfWord]
      omega

theorem word_length_eq_counts (word : LimbWord) :
    word.length = shortShootCountOfWord word + longShootCountOfWord word := by
  induction word with
  | nil => rfl
  | cons step rest ih =>
    cases step with
    | shortStep =>
      simp only [List.length_cons, shortShootCountOfWord, longShootCountOfWord]
      omega
    | longStep =>
      simp only [List.length_cons, shortShootCountOfWord, longShootCountOfWord]
      omega

/-- **Planting after a fixed shoot word scales differences by
    `2 ^ (r + 2 g + 2) / 3 ^ (r + g)`.** -/
theorem planting_after_word_difference {word : LimbWord} {seed seed' b b' : Nat}
    (h : followWord word seed = some b) (h' : followWord word seed' = some b') :
    3 ^ (shortShootCountOfWord word + longShootCountOfWord word) * sprout b +
        2 ^ (shortShootCountOfWord word + 2 * longShootCountOfWord word + 2) * seed' =
      3 ^ (shortShootCountOfWord word + longShootCountOfWord word) * sprout b' +
        2 ^ (shortShootCountOfWord word + 2 * longShootCountOfWord word + 2) * seed := by
  have hd := followWord_difference word h h'
  rw [word_length_eq_counts, totalDoublings_eq_counts] at hd
  unfold sprout
  have m := congrArg (fun t => 4 * t) hd
  simp only [Nat.mul_add] at m
  have p2 : 2 ^ (shortShootCountOfWord word + 2 * longShootCountOfWord word + 2) =
      4 * 2 ^ (shortShootCountOfWord word + 2 * longShootCountOfWord word) := by
    rw [Nat.pow_add]
    have h4 : 2 ^ 2 = 4 := by decide
    rw [h4, Nat.mul_comm]
  rw [p2]
  have c1 : 4 * (3 ^ (shortShootCountOfWord word + longShootCountOfWord word) * b) =
      3 ^ (shortShootCountOfWord word + longShootCountOfWord word) * (4 * b) := by ac_rfl
  have c2 : 4 * (3 ^ (shortShootCountOfWord word + longShootCountOfWord word) * b') =
      3 ^ (shortShootCountOfWord word + longShootCountOfWord word) * (4 * b') := by ac_rfl
  have expandL : ∀ q b, 3 ^ q * (4 * b + 1) = 3 ^ q * (4 * b) + 3 ^ q := by
    intro q b; rw [Nat.mul_add, Nat.mul_one]
  rw [expandL, expandL]
  have c3 : 4 * (2 ^ (shortShootCountOfWord word + 2 * longShootCountOfWord word) * seed') =
      4 * 2 ^ (shortShootCountOfWord word + 2 * longShootCountOfWord word) * seed' := by
    rw [Nat.mul_assoc]
  have c4 : 4 * (2 ^ (shortShootCountOfWord word + 2 * longShootCountOfWord word) * seed) =
      4 * 2 ^ (shortShootCountOfWord word + 2 * longShootCountOfWord word) * seed := by
    rw [Nat.mul_assoc]
  omega


/-! ## Index distances inside one stand -/

/-- A same-shape planting link, recorded by stand indices: limb `source` has a
    bearer reached from its seed by the shoot word `word`, and planting that
    bearer gives the seed of limb `target` of the same stand. The stand seeds
    are `seedBase + standStep * index`. -/
def SameShapePlantingLink (word : LimbWord) (seedBase standStep source target : Nat) : Prop :=
  ∃ bearer, followWord word (seedBase + standStep * source) = some bearer ∧
    sprout bearer = seedBase + standStep * target

/-- Index form of the difference law for two same-shape planting links that use
    the same shoot word inside the same stand. -/
theorem sameShapePlantingLink_index_difference {word : LimbWord}
    {seedBase standStep a b a' b' : Nat} (hstep : standStep ≥ 1)
    (h : SameShapePlantingLink word seedBase standStep a b)
    (h' : SameShapePlantingLink word seedBase standStep a' b') :
    3 ^ (shortShootCountOfWord word + longShootCountOfWord word) * b +
        2 ^ (shortShootCountOfWord word + 2 * longShootCountOfWord word + 2) * a' =
      3 ^ (shortShootCountOfWord word + longShootCountOfWord word) * b' +
        2 ^ (shortShootCountOfWord word + 2 * longShootCountOfWord word + 2) * a := by
  obtain ⟨bearer, hb, hp⟩ := h
  obtain ⟨bearer', hb', hp'⟩ := h'
  have hd := planting_after_word_difference hb hb'
  rw [hp, hp'] at hd
  generalize shortShootCountOfWord word + longShootCountOfWord word = q at hd ⊢
  generalize shortShootCountOfWord word + 2 * longShootCountOfWord word + 2 = p at hd ⊢
  have ex : ∀ k i, 3 ^ q * (seedBase + standStep * i) + k =
      3 ^ q * seedBase + 3 ^ q * standStep * i + k := by
    intro k i; rw [Nat.mul_add, Nat.mul_assoc]
  have ex2 : ∀ k i, k + 2 ^ p * (seedBase + standStep * i) =
      k + 2 ^ p * seedBase + 2 ^ p * standStep * i := by
    intro k i; rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
  rw [ex, ex, ex2, ex2] at hd
  -- cancel constants and standStep
  have hcancel : 3 ^ q * standStep * b + 2 ^ p * standStep * a' =
      3 ^ q * standStep * b' + 2 ^ p * standStep * a := by omega
  have f1 : ∀ i, 3 ^ q * standStep * i = standStep * (3 ^ q * i) := by intro i; ac_rfl
  have f2 : ∀ i, 2 ^ p * standStep * i = standStep * (2 ^ p * i) := by intro i; ac_rfl
  rw [f1, f1, f2, f2, ← Nat.mul_add, ← Nat.mul_add] at hcancel
  exact Nat.eq_of_mul_eq_mul_left hstep hcancel

/-- **Consecutive index distances scale by the slope.**
    If limb `a` plants limb `b` and limb `b` plants limb `c` by the same shoot
    word inside the same stand, then
    `3 ^ (r + g) * (distance from b to c) = 2 ^ (r + 2 g + 2) * (distance from a to b)`,
    stated for upward links (`a ≤ b ≤ c`) and downward links (`c ≤ b ≤ a`). -/
theorem consecutive_index_distances_scale {word : LimbWord}
    {seedBase standStep a b c : Nat} (hstep : standStep ≥ 1)
    (h1 : SameShapePlantingLink word seedBase standStep a b)
    (h2 : SameShapePlantingLink word seedBase standStep b c) :
    (a ≤ b → b ≤ c ∧
      3 ^ (shortShootCountOfWord word + longShootCountOfWord word) * (c - b) =
        2 ^ (shortShootCountOfWord word + 2 * longShootCountOfWord word + 2) * (b - a)) ∧
    (b ≤ a → c ≤ b ∧
      3 ^ (shortShootCountOfWord word + longShootCountOfWord word) * (b - c) =
        2 ^ (shortShootCountOfWord word + 2 * longShootCountOfWord word + 2) * (a - b)) := by
  have hd := sameShapePlantingLink_index_difference hstep h1 h2
  generalize shortShootCountOfWord word + longShootCountOfWord word = q at hd ⊢
  generalize shortShootCountOfWord word + 2 * longShootCountOfWord word + 2 = p at hd ⊢
  have hq : 1 ≤ 3 ^ q := Nat.pow_pos (by omega)
  have hp : 1 ≤ 2 ^ p := Nat.pow_pos (by omega)
  constructor
  · intro hab
    have hbc : b ≤ c := by
      rcases Nat.lt_or_ge c b with hlt | hge
      · exfalso
        have e1 : 3 ^ q * c < 3 ^ q * b := Nat.mul_lt_mul_of_pos_left hlt hq
        have e2 : 2 ^ p * a ≤ 2 ^ p * b := Nat.mul_le_mul_left _ hab
        omega
      · exact hge
    refine ⟨hbc, ?_⟩
    have s1 : 3 ^ q * (c - b) + 3 ^ q * b = 3 ^ q * c := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hbc]
    have s2 : 2 ^ p * (b - a) + 2 ^ p * a = 2 ^ p * b := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hab]
    omega
  · intro hba
    have hcb : c ≤ b := by
      rcases Nat.lt_or_ge b c with hlt | hge
      · exfalso
        have e1 : 3 ^ q * b < 3 ^ q * c := Nat.mul_lt_mul_of_pos_left hlt hq
        have e2 : 2 ^ p * b ≤ 2 ^ p * a := Nat.mul_le_mul_left _ hba
        omega
      · exact hge
    refine ⟨hcb, ?_⟩
    have s1 : 3 ^ q * (b - c) + 3 ^ q * c = 3 ^ q * b := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hcb]
    have s2 : 2 ^ p * (a - b) + 2 ^ p * b = 2 ^ p * a := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hba]
    omega


/-! ## Direction is preserved, and closed walks force self-planting -/

/-- If a link does not move the index, the next link does not move it either. -/
theorem link_equal_propagates {word : LimbWord} {seedBase standStep a b c : Nat}
    (hstep : standStep ≥ 1)
    (h1 : SameShapePlantingLink word seedBase standStep a b)
    (h2 : SameShapePlantingLink word seedBase standStep b c) (hab : a = b) : b = c := by
  have hd := sameShapePlantingLink_index_difference hstep h1 h2
  subst hab
  have hq : 0 < 3 ^ (shortShootCountOfWord word + longShootCountOfWord word) := Nat.pow_pos (by omega)
  exact Nat.eq_of_mul_eq_mul_left hq (by omega)

/-- A walk of same-shape planting links inside one stand, listed by its indices. -/
def SameShapePlantingWalk (word : LimbWord) (seedBase standStep : Nat) : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest =>
      SameShapePlantingLink word seedBase standStep a b ∧
        SameShapePlantingWalk word seedBase standStep (b :: rest)

theorem walk_tail {word : LimbWord} {seedBase standStep a : Nat} {rest : List Nat}
    (h : SameShapePlantingWalk word seedBase standStep (a :: rest)) :
    SameShapePlantingWalk word seedBase standStep rest := by
  cases rest with
  | nil => trivial
  | cons b rest' => exact h.2

/-- Along a walk, an upward first step keeps every later index at least as large,
    a downward first step keeps every later index at most as large, and a
    stationary first step keeps every later index equal. -/
theorem walk_direction {word : LimbWord} {seedBase standStep : Nat} (hstep : standStep ≥ 1) :
    ∀ (a b : Nat) (rest : List Nat),
      SameShapePlantingWalk word seedBase standStep (a :: b :: rest) →
      (a ≤ b → ∀ x ∈ b :: rest, b ≤ x) ∧
      (b ≤ a → ∀ x ∈ b :: rest, x ≤ b) ∧
      (a = b → ∀ x ∈ b :: rest, x = b) := by
  intro a b rest
  induction rest generalizing a b with
  | nil =>
    intro _
    refine ⟨fun _ x hx => ?_, fun _ x hx => ?_, fun _ x hx => ?_⟩ <;>
      (simp at hx; omega)
  | cons c rest' ih =>
    intro hw
    have h1 : SameShapePlantingLink word seedBase standStep a b := hw.1
    have h2 : SameShapePlantingLink word seedBase standStep b c := hw.2.1
    have htail : SameShapePlantingWalk word seedBase standStep (b :: c :: rest') := hw.2
    have ih' := ih b c htail
    have hscale := consecutive_index_distances_scale hstep h1 h2
    refine ⟨?_, ?_, ?_⟩
    · intro hab x hx
      have hbc : b ≤ c := (hscale.1 hab).1
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Nat.le_refl _
      · have := ih'.1 hbc x hx'
        omega
    · intro hba x hx
      have hcb : c ≤ b := (hscale.2 hba).1
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Nat.le_refl _
      · have := ih'.2.1 hcb x hx'
        omega
    · intro hab x hx
      have hbc : b = c := link_equal_propagates hstep h1 h2 hab
      rcases List.mem_cons.mp hx with rfl | hx'
      · rfl
      · have := ih'.2.2 hbc x hx'
        omega

/-- Every index on a closed walk equals the starting index. -/
theorem closed_walk_indices_equal {word : LimbWord} {seedBase standStep a b : Nat}
    {rest : List Nat} (hstep : standStep ≥ 1)
    (hw : SameShapePlantingWalk word seedBase standStep (a :: b :: rest))
    (hclosed : (b :: rest).getLast (by simp) = a) :
    ∀ x ∈ a :: b :: rest, x = a := by
  have hdir := walk_direction hstep a b rest hw
  have hlast_mem : (b :: rest).getLast (by simp) ∈ b :: rest := List.getLast_mem _
  have hall : ∀ x ∈ b :: rest, x = a := by
    intro x hx
    rcases Nat.lt_trichotomy a b with hlt | heq | hgt
    · have h1 := (hdir.1 (Nat.le_of_lt hlt)) _ hlast_mem
      rw [hclosed] at h1
      omega
    · have := (hdir.2.2 heq) x hx
      omega
    · have h1 := (hdir.2.1 (Nat.le_of_lt hgt)) _ hlast_mem
      rw [hclosed] at h1
      omega
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · rfl
  · exact hall x hx'

/-- In a walk whose listed indices are all equal, each step is a self-planting. -/
theorem walk_steps_self_of_all_equal {word : LimbWord} {seedBase standStep start : Nat} :
    ∀ (l : List Nat), SameShapePlantingWalk word seedBase standStep l →
      (∀ x ∈ l, x = start) →
      ∀ (pre : List Nat) (u v : Nat) (post : List Nat), l = pre ++ u :: v :: post →
        SameShapePlantingLink word seedBase standStep u u := by
  intro l
  induction l with
  | nil =>
    intro _ _ pre u v post heq
    cases pre <;> simp at heq
  | cons a rest ih =>
    intro hw hall pre u v post heq
    cases pre with
    | cons p pre' =>
      simp only [List.cons_append, List.cons.injEq] at heq
      exact ih (walk_tail hw) (fun x hx => hall x (List.mem_cons_of_mem _ hx)) pre' u v post heq.2
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq
      obtain ⟨hau, hrest⟩ := heq
      subst hau
      cases rest with
      | nil => simp at hrest
      | cons b rest' =>
        have h1 : SameShapePlantingLink word seedBase standStep a b := hw.1
        have ha : a = start := hall a (by simp)
        have hb : b = start := hall b (by simp)
        rw [ha, hb] at h1
        rw [ha]
        exact h1

/-- **A closed walk of same-shape plantings consists of self-plantings.** -/
theorem closed_walk_steps_are_self_plantings {word : LimbWord} {seedBase standStep a b : Nat}
    {rest : List Nat} (hstep : standStep ≥ 1)
    (hw : SameShapePlantingWalk word seedBase standStep (a :: b :: rest))
    (hclosed : (b :: rest).getLast (by simp) = a)
    (pre : List Nat) (u v : Nat) (post : List Nat)
    (hsplit : a :: b :: rest = pre ++ u :: v :: post) :
    SameShapePlantingLink word seedBase standStep u u :=
  walk_steps_self_of_all_equal _ hw (closed_walk_indices_equal hstep hw hclosed) pre u v post hsplit

/-- **No closed walk through two distinct limbs of one exact shape.**
    If a closed walk of same-shape planting links visits two indices, they are equal. -/
theorem closed_walk_no_two_distinct_limbs {word : LimbWord} {seedBase standStep a b : Nat}
    {rest : List Nat} (hstep : standStep ≥ 1)
    (hw : SameShapePlantingWalk word seedBase standStep (a :: b :: rest))
    (hclosed : (b :: rest).getLast (by simp) = a)
    {u v : Nat} (hu : u ∈ a :: b :: rest) (hv : v ∈ a :: b :: rest) : u = v := by
  have hall := closed_walk_indices_equal hstep hw hclosed
  rw [hall u hu, hall v hv]

/-! ## Factors of three and finite forward chains -/

/-- `3 ^ b` and `2 ^ a` are coprime, so `3 ^ b ∣ 2 ^ a * c → 3 ^ b ∣ c`. -/
theorem three_pow_dvd_of_two_pow_mul {a b c : Nat} (h : 3 ^ b ∣ 2 ^ a * c) : 3 ^ b ∣ c := by
  have hcop : Nat.Coprime (3 ^ b) (2 ^ a) :=
    Nat.Coprime.pow b a (by decide : Nat.Coprime 3 2)
  exact hcop.dvd_of_dvd_mul_left h

theorem three_does_not_divide_two_pow (n : Nat) : ¬ 3 ∣ 2 ^ n := by
  induction n with
  | zero => intro h; omega
  | succ k ih =>
    intro h
    rw [Nat.pow_succ] at h
    obtain ⟨t, ht⟩ := h
    -- 2^k * 2 = 3 * t, so 2^k is divisible by 3
    have : 3 ∣ 2 ^ k := by omega
    exact ih this

theorem three_pow_ne_two_pow {m n : Nat} (hm : 1 ≤ m) : 3 ^ m ≠ 2 ^ n := by
  intro h
  have h3 : 3 ∣ 3 ^ m := ⟨3 ^ (m - 1), by
    rw [← Nat.pow_succ']
    congr 1
    omega⟩
  rw [h] at h3
  exact three_does_not_divide_two_pow n h3

/-- One upward repetition: the next distance is divisible by exactly `r + g` fewer
    factors of three, in the sense that `3 ^ (r + g)` divides the current distance. -/
theorem upward_step_current_distance_dvd_three_pow {word : LimbWord}
    {seedBase standStep a b c : Nat} (hstep : standStep ≥ 1)
    (h1 : SameShapePlantingLink word seedBase standStep a b)
    (h2 : SameShapePlantingLink word seedBase standStep b c) (hab : a ≤ b) :
    3 ^ (shortShootCountOfWord word + longShootCountOfWord word) ∣ (b - a) := by
  have hs := (consecutive_index_distances_scale hstep h1 h2).1 hab
  have heq := hs.2
  have hdvd : 3 ^ (shortShootCountOfWord word + longShootCountOfWord word) ∣
      2 ^ (shortShootCountOfWord word + 2 * longShootCountOfWord word + 2) * (b - a) :=
    ⟨c - b, heq.symm⟩
  exact three_pow_dvd_of_two_pow_mul hdvd

/-- One downward repetition: `3 ^ (r + g)` divides the current distance `a - b`. -/
theorem downward_step_current_distance_dvd_three_pow {word : LimbWord}
    {seedBase standStep a b c : Nat} (hstep : standStep ≥ 1)
    (h1 : SameShapePlantingLink word seedBase standStep a b)
    (h2 : SameShapePlantingLink word seedBase standStep b c) (hba : b ≤ a) :
    3 ^ (shortShootCountOfWord word + longShootCountOfWord word) ∣ (a - b) := by
  have hs := (consecutive_index_distances_scale hstep h1 h2).2 hba
  have heq := hs.2
  have hdvd : 3 ^ (shortShootCountOfWord word + longShootCountOfWord word) ∣
      2 ^ (shortShootCountOfWord word + 2 * longShootCountOfWord word + 2) * (a - b) :=
    ⟨b - c, heq.symm⟩
  exact three_pow_dvd_of_two_pow_mul hdvd

/-- The distance after `n` links of a walk, as a natural number, when the walk is
    monotone. We record the divisibility accumulated along upward walks. -/
theorem upward_walk_three_pow_dvd :
    ∀ (n : Nat) {word : LimbWord} {seedBase standStep : Nat}, standStep ≥ 1 →
    ∀ (a b : Nat) (rest : List Nat),
      SameShapePlantingWalk word seedBase standStep (a :: b :: rest) →
      rest.length + 1 ≥ n + 1 → a < b →
      3 ^ ((shortShootCountOfWord word + longShootCountOfWord word) * n) ∣ (b - a) := by
  intro n
  induction n with
  | zero =>
    intro word seedBase standStep _ a b rest _ _ _
    simp
  | succ n ih =>
    intro word seedBase standStep hstep a b rest hw hlen hab
    cases rest with
    | nil => simp at hlen
    | cons c rest' =>
      have h1 : SameShapePlantingLink word seedBase standStep a b := hw.1
      have h2 : SameShapePlantingLink word seedBase standStep b c := hw.2.1
      have hscale := (consecutive_index_distances_scale hstep h1 h2).1 (Nat.le_of_lt hab)
      have hbc : b ≤ c := hscale.1
      have heq := hscale.2
      -- b < c because distance nonzero
      have hq : 0 < 3 ^ (shortShootCountOfWord word + longShootCountOfWord word) := Nat.pow_pos (by omega)
      have hp : 0 < 2 ^ (shortShootCountOfWord word + 2 * longShootCountOfWord word + 2) := Nat.pow_pos (by omega)
      have hblt : b < c := by
        rcases Nat.lt_or_ge b c with h | h
        · exact h
        · exfalso
          have : c - b = 0 := by omega
          rw [this, Nat.mul_zero] at heq
          have : b - a = 0 := by
            rcases Nat.mul_eq_zero.mp heq.symm with h0 | h0
            · omega
            · exact h0
          omega
      have hlen' : rest'.length + 1 ≥ n + 1 := by simp at hlen; omega
      have ihc := ih hstep b c rest' hw.2 hlen' hblt
      -- 3^(q*(n+1)) ∣ b - a
      -- 3^q * (c - b) = 2^p * (b - a), and 3^(q*n) ∣ c - b
      obtain ⟨k, hk⟩ := ihc
      -- c - b = 3^(q*n) * k
      have hdvd_next : 3 ^ ((shortShootCountOfWord word + longShootCountOfWord word) * n) ∣ (c - b) := ⟨k, hk⟩
      have hmul : 3 ^ (shortShootCountOfWord word + longShootCountOfWord word) * (c - b) =
          2 ^ (shortShootCountOfWord word + 2 * longShootCountOfWord word + 2) * (b - a) := heq
      have hdvd : 3 ^ ((shortShootCountOfWord word + longShootCountOfWord word) * (n + 1)) ∣
          2 ^ (shortShootCountOfWord word + 2 * longShootCountOfWord word + 2) * (b - a) := by
        rw [← hmul]
        have hpow : 3 ^ ((shortShootCountOfWord word + longShootCountOfWord word) * (n + 1)) =
            3 ^ (shortShootCountOfWord word + longShootCountOfWord word) *
              3 ^ ((shortShootCountOfWord word + longShootCountOfWord word) * n) := by
          rw [← Nat.pow_add]
          congr 1
          rw [Nat.mul_succ, Nat.add_comm]
        rw [hpow]
        exact Nat.mul_dvd_mul_left _ hdvd_next
      exact three_pow_dvd_of_two_pow_mul hdvd

/-- **Finite forward chains.** If the shoot word from the seed to the bearer is
    nonempty, an upward walk of `n` further links with a nonzero first distance
    satisfies `3 ^ ((r + g) * n) ≤ b - a`, so `n` is bounded by the first distance. -/
theorem upward_walk_length_bounded {n : Nat} {word : LimbWord} {seedBase standStep a b : Nat}
    {rest : List Nat} (hstep : standStep ≥ 1) (_hword : 1 ≤ word.length)
    (hw : SameShapePlantingWalk word seedBase standStep (a :: b :: rest))
    (hlen : rest.length + 1 ≥ n + 1) (hab : a < b) :
    3 ^ ((shortShootCountOfWord word + longShootCountOfWord word) * n) ≤ b - a := by
  have hdvd := upward_walk_three_pow_dvd n hstep a b rest hw hlen hab
  have hpos : 0 < b - a := by omega
  exact Nat.le_of_dvd hpos hdvd

theorem downward_walk_three_pow_dvd :
    ∀ (n : Nat) {word : LimbWord} {seedBase standStep : Nat}, standStep ≥ 1 →
    ∀ (a b : Nat) (rest : List Nat),
      SameShapePlantingWalk word seedBase standStep (a :: b :: rest) →
      rest.length + 1 ≥ n + 1 → b < a →
      3 ^ ((shortShootCountOfWord word + longShootCountOfWord word) * n) ∣ (a - b) := by
  intro n
  induction n with
  | zero =>
    intro word seedBase standStep _ a b rest _ _ _
    simp
  | succ n ih =>
    intro word seedBase standStep hstep a b rest hw hlen hba
    cases rest with
    | nil => simp at hlen
    | cons c rest' =>
      have h1 : SameShapePlantingLink word seedBase standStep a b := hw.1
      have h2 : SameShapePlantingLink word seedBase standStep b c := hw.2.1
      have hscale := (consecutive_index_distances_scale hstep h1 h2).2 (Nat.le_of_lt hba)
      have hcb : c ≤ b := hscale.1
      have heq := hscale.2
      have hclt : c < b := by
        rcases Nat.lt_or_ge c b with h | h
        · exact h
        · exfalso
          have hz : b - c = 0 := by omega
          rw [hz, Nat.mul_zero] at heq
          have : a - b = 0 := by
            rcases Nat.mul_eq_zero.mp heq.symm with h0 | h0
            · exact absurd h0 (by have := Nat.pow_pos (n := shortShootCountOfWord word + 2 * longShootCountOfWord word + 2) (a := 2) (by omega); omega)
            · exact h0
          omega
      have hlen' : rest'.length + 1 ≥ n + 1 := by simp at hlen; omega
      have ihc := ih hstep b c rest' hw.2 hlen' hclt
      have hmul : 3 ^ (shortShootCountOfWord word + longShootCountOfWord word) * (b - c) =
          2 ^ (shortShootCountOfWord word + 2 * longShootCountOfWord word + 2) * (a - b) := heq
      have hdvd : 3 ^ ((shortShootCountOfWord word + longShootCountOfWord word) * (n + 1)) ∣
          2 ^ (shortShootCountOfWord word + 2 * longShootCountOfWord word + 2) * (a - b) := by
        rw [← hmul]
        have hpow : 3 ^ ((shortShootCountOfWord word + longShootCountOfWord word) * (n + 1)) =
            3 ^ (shortShootCountOfWord word + longShootCountOfWord word) *
              3 ^ ((shortShootCountOfWord word + longShootCountOfWord word) * n) := by
          rw [← Nat.pow_add]
          congr 1
          rw [Nat.mul_succ, Nat.add_comm]
        rw [hpow]
        exact Nat.mul_dvd_mul_left _ ihc
      exact three_pow_dvd_of_two_pow_mul hdvd

theorem downward_walk_length_bounded {n : Nat} {word : LimbWord} {seedBase standStep a b : Nat}
    {rest : List Nat} (hstep : standStep ≥ 1)
    (hw : SameShapePlantingWalk word seedBase standStep (a :: b :: rest))
    (hlen : rest.length + 1 ≥ n + 1) (hba : b < a) :
    3 ^ ((shortShootCountOfWord word + longShootCountOfWord word) * n) ≤ a - b := by
  have hdvd := downward_walk_three_pow_dvd n hstep a b rest hw hlen hba
  exact Nat.le_of_dvd (by omega) hdvd

/-- If the shoot word from the seed to the bearer has at least one shoot, the
    bound `3 ^ n ≤ distance` holds, so the number of further links is bounded. -/
theorem three_pow_le_three_pow_mul {q n : Nat} (hq : 1 ≤ q) : 3 ^ n ≤ 3 ^ (q * n) := by
  apply Nat.pow_le_pow_right (by omega)
  exact Nat.le_mul_of_pos_left n hq

theorem word_length_pos_counts {word : LimbWord} (h : 1 ≤ word.length) :
    1 ≤ shortShootCountOfWord word + longShootCountOfWord word := by
  rw [← word_length_eq_counts]; exact h

/-! ## Worked stand `R R G R` -/

/-- Seed of limb `i` in the `R R G R` stand. -/
def rrgrSeed (i : Nat) : Nat := 557 + 1944 * i

/-- Collar of limb `i` in the `R R G R` stand. -/
def rrgrCollar (i : Nat) : Nat := 247 + 864 * i

/-- The shoot word from the seed down to the collar is `R R`. -/
def rrgrCollarWord : LimbWord := [SegmentStep.shortStep, SegmentStep.shortStep]

theorem rrgrCollarWord_counts :
    shortShootCountOfWord rrgrCollarWord + longShootCountOfWord rrgrCollarWord = 2 ∧
    shortShootCountOfWord rrgrCollarWord + 2 * longShootCountOfWord rrgrCollarWord + 2 = 4 := by
  decide

theorem rrgr_seed_to_collar (i : Nat) :
    followWord rrgrCollarWord (rrgrSeed i) = some (rrgrCollar i) := by
  have h := r2g1r1_stand_collar i
  unfold rrgrCollarWord followWord applyStep rrgrSeed rrgrCollar
  -- use shortShoot checked
  have s1 : shortShoot (557 + 1944 * i) = some (371 + 1296 * i) := by
    unfold shortShoot
    rw [ite_eq_left ⟨by omega, by omega⟩]
    unfold shortShootRaw
    congr 1
    omega
  have s2 : shortShoot (371 + 1296 * i) = some (247 + 864 * i) := by
    unfold shortShoot
    rw [ite_eq_left ⟨by omega, by omega⟩]
    unfold shortShootRaw
    congr 1
    omega
  simp [followWord, applyStep, s1, s2]

/-- The collar of limb `i` plants the seed of limb `j` exactly when `9 * j = 16 * i + 2`. -/
theorem rrgr_collar_plants_iff (i j : Nat) :
    sprout (rrgrCollar i) = rrgrSeed j ↔ 9 * j = 16 * i + 2 := by
  unfold sprout rrgrCollar rrgrSeed
  omega

theorem rrgr_collar_link_iff (i j : Nat) :
    SameShapePlantingLink rrgrCollarWord 557 1944 i j ↔ 9 * j = 16 * i + 2 := by
  constructor
  · rintro ⟨bearer, hb, hp⟩
    have hc := rrgr_seed_to_collar i
    unfold rrgrSeed at hc
    rw [hc] at hb
    injection hb with hb
    subst hb
    exact (rrgr_collar_plants_iff i j).mp hp
  · intro h
    refine ⟨rrgrCollar i, ?_, ?_⟩
    · have hc := rrgr_seed_to_collar i
      unfold rrgrSeed at hc
      exact hc
    · exact (rrgr_collar_plants_iff i j).mpr h

theorem rrgr_chain_links :
    SameShapePlantingLink rrgrCollarWord 557 1944 208 370 ∧
    SameShapePlantingLink rrgrCollarWord 557 1944 370 658 ∧
    SameShapePlantingLink rrgrCollarWord 557 1944 658 1170 := by
  refine ⟨(rrgr_collar_link_iff 208 370).mpr (by decide),
    (rrgr_collar_link_iff 370 658).mpr (by decide),
    (rrgr_collar_link_iff 658 1170).mpr (by decide)⟩

/-- Index distances along `208 → 370 → 658 → 1170`, with their factorizations. -/
theorem rrgr_chain_index_distances :
    370 - 208 = 162 ∧ 658 - 370 = 288 ∧ 1170 - 658 = 512 ∧
    162 = 2 * 3 ^ 4 ∧ 288 = 2 ^ 5 * 3 ^ 2 ∧ 512 = 2 ^ 9 ∧
    9 * 288 = 16 * 162 ∧ 9 * 512 = 16 * 288 := by
  decide

/-- The limb planted by the collar of limb `1170` is not in the stand:
    `9` does not divide `16 * 1170 + 2`. -/
theorem rrgr_chain_stops_after_1170 : ¬ ∃ j, 9 * j = 16 * 1170 + 2 := by
  rintro ⟨j, hj⟩
  omega

/-- No limb of the stand is planted by its own collar. -/
theorem rrgr_no_self_planting (i : Nat) : ¬ 9 * i = 16 * i + 2 := by
  omega

/-- Upward form with the explicit base three: `3 ^ n ≤ b - a`. -/
theorem upward_walk_length_bounded_by_three_pow {n : Nat} {word : LimbWord}
    {seedBase standStep a b : Nat} {rest : List Nat} (hstep : standStep ≥ 1)
    (hword : 1 ≤ word.length)
    (hw : SameShapePlantingWalk word seedBase standStep (a :: b :: rest))
    (hlen : rest.length + 1 ≥ n + 1) (hab : a < b) : 3 ^ n ≤ b - a :=
  Nat.le_trans (three_pow_le_three_pow_mul (word_length_pos_counts hword))
    (upward_walk_length_bounded hstep hword hw hlen hab)

/-- Downward form with the explicit base three: `3 ^ n ≤ a - b`. -/
theorem downward_walk_length_bounded_by_three_pow {n : Nat} {word : LimbWord}
    {seedBase standStep a b : Nat} {rest : List Nat} (hstep : standStep ≥ 1)
    (hword : 1 ≤ word.length)
    (hw : SameShapePlantingWalk word seedBase standStep (a :: b :: rest))
    (hlen : rest.length + 1 ≥ n + 1) (hba : b < a) : 3 ^ n ≤ a - b :=
  Nat.le_trans (three_pow_le_three_pow_mul (word_length_pos_counts hword))
    (downward_walk_length_bounded hstep hw hlen hba)
end LeanStructural
