import ThreeSegmentSealed
import JointsAndVines

/-!
# JointProfileReconstruction

Pure `Nat` formalization (0 sorry, standard axioms only).

Two groups of results.

1. **Three-segment divisibility route.** The Balance Point of the three-segment green-start
   stand `G_a R_b G_c` is never a positive integer. The route uses the divisibility identity
   `slope * (3^a + 2^(2a-1) * (seed - 1)) = 3^(a+b) * reducedFactor`, the small-gap bound
   `0 < 2^m - 3^n < 2^(m-b)`, and a published gap bound between powers of two and three.
   Two published forms are admitted as explicit hypotheses:
   * `EllisonPowerGapBound` (already used by `ThreeSegmentSealed`): for `m > 27`,
     `2^(3m) ≤ (2^m - 3^n)^4`.
   * `TijdemanWangLemmaOne` (Tijdeman and Wang, 1988, Lemma 1, due to Ellison for `m > 27`):
     for `m > 10`, apart from the listed exceptional pairs,
     `|2^m - 3^n| > exp (m * (log 2 - 1/10))`.
     Since `e < 3`, that real bound implies the pure-`Nat` surrogate
     `2^(10m) < |2^m - 3^n|^10 * 3^m`, and the surrogate is what the hypothesis states.
   The surrogate implies the fourth-power bound, so the Tijdeman–Wang form is the stronger
   hypothesis. The route needs no weaker hypothesis than the existing one: the existing
   fourth-power hypothesis already suffices, because the small-gap bound gives
   `(2^m - 3^n)^4 < 2^(3m)` directly.

2. **Joint profiles.** A green-to-red joint `24 i + 17` and the seed `8 i + 5` share an index.
   The joint takes exactly one more red shoot than that seed, and the node reached after those
   red shoots is twice the seed's row node plus one. Reading the joint minus one gives the
   paired vine. Local identities for the green-segment groups and for paired shoots are
   included as well.
-/

namespace LeanStructural

/-! ## Part 1: three-segment divisibility route -/

/-- The exceptional pairs `(m, n)` of Tijdeman and Wang, Lemma 1. -/
def tijdemanWangException (m n : Nat) : Prop :=
  (m = 10 ∧ n = 6) ∨ (m = 11 ∧ n = 7) ∨ (m = 13 ∧ n = 8) ∨ (m = 14 ∧ n = 9) ∨
    (m = 16 ∧ n = 10) ∨ (m = 19 ∧ n = 12) ∨ (m = 27 ∧ n = 17)

instance (m n : Nat) : Decidable (tijdemanWangException m n) := by
  unfold tijdemanWangException
  infer_instance

/-- Tijdeman and Wang (1988), Lemma 1, in pure-`Nat` surrogate form.
The published statement says that for `m > 10`, apart from the seven exceptional pairs,
`|2^m - 3^n| > exp (m * (log 2 - 1/10))`. Raising to the tenth power and using `e < 3`
gives the surrogate below, which is therefore a consequence of the published lemma.
The absolute value is written as a sum of the two truncated differences. -/
def TijdemanWangLemmaOne : Prop :=
  ∀ m n : Nat, m > 10 → ¬ tijdemanWangException m n →
    2 ^ (10 * m) < (2 ^ m - 3 ^ n + (3 ^ n - 2 ^ m)) ^ 10 * 3 ^ m

/-- The surrogate gap bound forces the fourth-power gap bound. -/
theorem fourth_power_gap_of_surrogate (m gap : Nat)
    (h : 2 ^ (10 * m) < gap ^ 10 * 3 ^ m) :
    2 ^ (3 * m) ≤ gap ^ 4 := by
  by_cases hle : 2 ^ (3 * m) ≤ gap ^ 4
  · exact hle
  · exfalso
    have hlt : gap ^ 4 < 2 ^ (3 * m) := by omega
    have h20 : (gap ^ 4) ^ 5 < (2 ^ (3 * m)) ^ 5 := Nat.pow_lt_pow_left hlt (by decide)
    have e1 : (gap ^ 4) ^ 5 = gap ^ 20 := by rw [← Nat.pow_mul]
    have e2 : (2 ^ (3 * m)) ^ 5 = 2 ^ (15 * m) := by
      rw [← Nat.pow_mul]; congr 1; omega
    rw [e1, e2] at h20
    have h10 : (2 ^ (10 * m)) ^ 2 < (gap ^ 10 * 3 ^ m) ^ 2 := Nat.pow_lt_pow_left h (by decide)
    have e3 : (2 ^ (10 * m)) ^ 2 = 2 ^ (20 * m) := by
      rw [← Nat.pow_mul]; congr 1; omega
    have e4 : (gap ^ 10 * 3 ^ m) ^ 2 = gap ^ 20 * 3 ^ (2 * m) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]; congr 2 <;> omega
    rw [e3, e4] at h10
    -- 2^(20m) < gap^20 * 3^(2m) < 2^(15m) * 3^(2m)
    have hmul : gap ^ 20 * 3 ^ (2 * m) < 2 ^ (15 * m) * 3 ^ (2 * m) :=
      Nat.mul_lt_mul_of_pos_right h20 (Nat.pow_pos (by decide))
    have hchain : 2 ^ (20 * m) < 2 ^ (15 * m) * 3 ^ (2 * m) := Nat.lt_trans h10 hmul
    have hsplit : 2 ^ (20 * m) = 2 ^ (15 * m) * 2 ^ (5 * m) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hsplit] at hchain
    have hpow : 2 ^ (5 * m) < 3 ^ (2 * m) :=
      Nat.lt_of_mul_lt_mul_left hchain
    have e5 : (2 : Nat) ^ (5 * m) = 32 ^ m := by
      rw [Nat.pow_mul]
    have e6 : (3 : Nat) ^ (2 * m) = 9 ^ m := by
      rw [Nat.pow_mul]
    rw [e5, e6] at hpow
    have hle2 : 9 ^ m ≤ 32 ^ m := Nat.pow_le_pow_left (by decide) m
    omega

/-- The four leftover pairs of the divisibility route violate the small-gap bound
`2^m - 3^n < 2^(m-b)`, where `b = 2n + 2 - m`. -/
theorem threeSeg_leftover_pairs_violate_small_gap :
    ¬ (2 ^ 10 - 3 ^ 6 < 2 ^ (10 - 4)) ∧
    ¬ (2 ^ 13 - 3 ^ 8 < 2 ^ (13 - 5)) ∧
    ¬ (2 ^ 16 - 3 ^ 10 < 2 ^ (16 - 6)) ∧
    ¬ (2 ^ 27 - 3 ^ 17 < 2 ^ (27 - 9)) := by
  decide

/-- **Divisibility route, with the existing fourth-power hypothesis.**
No positive Starting Seed sits on the Balance Point of an outgrowing three-segment
green-start stand. This is the route through the divisibility identity and the small gap
`2^m - 3^n < 2^(m-b)`; it uses the same hypothesis as `ThreeSegmentSealed`. -/
theorem threeSeg_divisibilityRoute_balance_never_positive_int_of_ellison
    (hEllison : EllisonPowerGapBound)
    (a b c seed : Nat) (ha : a ≥ 1) (hb : b ≥ 1) (hc : c ≥ 1) (hSeed : seed ≥ 1)
    (hOut : 3 ^ (a + b + c) < 2 ^ (2 * a + b + 2 * c + 2)) :
    threeSegSlope a b c * seed + threeSegConstNeg a b c ≠ threeSegConstPos a b c :=
  threeSeg_balance_never_positive_int_of_ellison hEllison a b c seed ha hb hc hSeed hOut

/-- The small gap forces `m ≥ 10` and the strict fourth-power inequality, restated
so the route can be read off directly. -/
theorem threeSeg_divisibilityRoute_small_gap (a b c seed : Nat)
    (ha : a ≥ 1) (hb : b ≥ 1) (hc : c ≥ 1) (hSeed : seed ≥ 1)
    (hOut : 2 ^ (2 * a + b + 2 * c + 2) > 3 ^ (a + b + c))
    (hBal : threeSegSlope a b c * seed + threeSegConstNeg a b c = threeSegConstPos a b c) :
    0 < 2 ^ (2 * a + b + 2 * c + 2) - 3 ^ (a + b + c) ∧
    2 ^ (2 * a + b + 2 * c + 2) - 3 ^ (a + b + c) < 2 ^ (2 * a + 2 * c + 2) ∧
    2 * a + b + 2 * c + 2 ≥ 10 ∧
    (2 ^ (2 * a + b + 2 * c + 2) - 3 ^ (a + b + c)) ^ 4 <
      2 ^ (3 * (2 * a + b + 2 * c + 2)) := by
  have hGap := threeSeg_balance_forces_gap_lt a b c seed ha hb hc hSeed hOut hBal
  have hForce := threeSeg_gap_forces_m_ge_ten_and_fourth_power a b c ha hb hc hOut hGap.2
  exact ⟨hGap.1, hGap.2, hForce.1, hForce.2⟩

/-- **Divisibility route, with the Tijdeman–Wang hypothesis.**
The hypothesis is stronger than `EllisonPowerGapBound` on `m > 27`, and it also covers
`11 ≤ m ≤ 27` except at the listed pairs. The four leftover pairs are excluded by the
small-gap bound itself, through the existing finite check. -/
theorem threeSeg_divisibilityRoute_balance_never_positive_int_of_tijdemanWang
    (hTW : TijdemanWangLemmaOne)
    (a b c seed : Nat) (ha : a ≥ 1) (hb : b ≥ 1) (hc : c ≥ 1) (hSeed : seed ≥ 1)
    (hOut : 3 ^ (a + b + c) < 2 ^ (2 * a + b + 2 * c + 2)) :
    threeSegSlope a b c * seed + threeSegConstNeg a b c ≠ threeSegConstPos a b c := by
  intro hBal
  have hRoute := threeSeg_divisibilityRoute_small_gap a b c seed ha hb hc hSeed (by omega) hBal
  let m := 2 * a + b + 2 * c + 2
  let n := a + b + c
  have hm10 : m ≥ 10 := hRoute.2.2.1
  have hfourth : (2 ^ m - 3 ^ n) ^ 4 < 2 ^ (3 * m) := hRoute.2.2.2
  have hlt : 3 ^ n < 2 ^ m := by omega
  by_cases hSmall : m ≤ 27
  · have hNo := threeSeg_no_small_gap_10_to_27 m n hm10 hSmall hlt
    omega
  · -- m > 27, so m > 10 and no listed exception has m > 27
    have hNotExc : ¬ tijdemanWangException m n := by
      intro hE
      unfold tijdemanWangException at hE
      omega
    have hSur := hTW m n (by omega) hNotExc
    have habs : 2 ^ m - 3 ^ n + (3 ^ n - 2 ^ m) = 2 ^ m - 3 ^ n := by omega
    rw [habs] at hSur
    have hBig := fourth_power_gap_of_surrogate m (2 ^ m - 3 ^ n) hSur
    omega

/-- The Tijdeman–Wang surrogate implies the existing fourth-power hypothesis. -/
theorem ellisonPowerGapBound_of_tijdemanWang (hTW : TijdemanWangLemmaOne) :
    EllisonPowerGapBound := by
  intro m n hm hlt
  have hNotExc : ¬ tijdemanWangException m n := by
    intro hE
    unfold tijdemanWangException at hE
    omega
  have hSur := hTW m n (by omega) hNotExc
  have habs : 2 ^ m - 3 ^ n + (3 ^ n - 2 ^ m) = 2 ^ m - 3 ^ n := by omega
  rw [habs] at hSur
  exact fourth_power_gap_of_surrogate m (2 ^ m - 3 ^ n) hSur


/-! ## Part 2: joint profiles -/

/-- Seed at index `index`: `8 * index + 5`. -/
def jointProfileSeed (index : Nat) : Nat := 8 * index + 5

/-- Green-to-red joint at index `index`: `24 * index + 17`. -/
def jointProfileJoint (index : Nat) : Nat := 24 * index + 17

/-- The joint and the seed at the same index satisfy `joint = 3 * seed + 2`. -/
theorem jointProfileJoint_eq_three_mul_seed_add_two (index : Nat) :
    jointProfileJoint index = 3 * jointProfileSeed index + 2 := by
  unfold jointProfileJoint jointProfileSeed
  omega

/-- Every green-to-red joint is the joint of its own index. -/
theorem greenToRedJoint_eq_jointProfileJoint {joint : Nat} (h : isGreenToRedJoint joint) :
    joint = jointProfileJoint ((joint - 17) / 24) := by
  unfold isGreenToRedJoint at h
  unfold jointProfileJoint
  omega

/-- The joint at every index is a green-to-red joint. -/
theorem jointProfileJoint_isGreenToRedJoint (index : Nat) :
    isGreenToRedJoint (jointProfileJoint index) := by
  unfold isGreenToRedJoint jointProfileJoint
  omega

/-- The seed at every index is a seed. -/
theorem jointProfileSeed_isSeed (index : Nat) : isSeed (jointProfileSeed index) := by
  unfold isSeed jointProfileSeed
  omega

/-- One red shoot from the joint gives twice the seed at the same index, plus one. -/
theorem jointProfile_shortShoot_joint (index : Nat) :
    shortShootRaw (jointProfileJoint index) = 2 * jointProfileSeed index + 1 := by
  unfold shortShootRaw jointProfileJoint jointProfileSeed
  omega

/-- The joint feeds a red shoot. -/
theorem jointProfileJoint_shortShootSource (index : Nat) :
    jointProfileJoint index % 3 = 2 := by
  unfold jointProfileJoint
  omega

/-- Lifting by `x ↦ 2x + 1` turns a red shoot into a red shoot:
`R (2x + 1) = 2 R(x) + 1`. -/
theorem shortShootRaw_two_mul_add_one {node : Nat} (h : node % 3 = 2) :
    (2 * node + 1) % 3 = 2 ∧
    shortShootRaw (2 * node + 1) = 2 * shortShootRaw node + 1 := by
  unfold shortShootRaw
  constructor
  · omega
  · omega

/-- A red run, stated through the exact product identity: `redSteps` red shoots lead from
`start` to `finish` when `start + 1 = 3^redSteps * t` and `finish + 1 = 2^redSteps * t`
for one common `t`. -/
def redRunProduct (redSteps start finish : Nat) : Prop :=
  ∃ t, start + 1 = 3 ^ redSteps * t ∧ finish + 1 = 2 ^ redSteps * t

/-- If the seed takes `redSteps` red shoots to `rowNode`, then the joint at the same index
takes `redSteps + 1` red shoots to `2 * rowNode + 1`. -/
theorem jointProfile_redRun_lift (index redSteps rowNode : Nat)
    (h : redRunProduct redSteps (jointProfileSeed index) rowNode) :
    redRunProduct (redSteps + 1) (jointProfileJoint index) (2 * rowNode + 1) := by
  obtain ⟨t, hs, hf⟩ := h
  refine ⟨t, ?_, ?_⟩
  · have hj := jointProfileJoint_eq_three_mul_seed_add_two index
    rw [Nat.pow_succ]
    have hc : 3 ^ redSteps * 3 * t = 3 * (3 ^ redSteps * t) := by
      rw [Nat.mul_comm (3 ^ redSteps) 3, Nat.mul_assoc]
    omega
  · rw [Nat.pow_succ]
    have hc : 2 ^ redSteps * 2 * t = 2 * (2 ^ redSteps * t) := by
      rw [Nat.mul_comm (2 ^ redSteps) 2, Nat.mul_assoc]
    omega

/-- Joint plus one is three times seed plus one. -/
theorem jointProfileJoint_add_one (index : Nat) :
    jointProfileJoint index + 1 = 3 * (jointProfileSeed index + 1) := by
  unfold jointProfileJoint jointProfileSeed
  omega

/-- If the row node feeds green, the lifted node after the red shoots is a vine. -/
theorem jointProfile_rowNode_green_gives_vine {rowNode : Nat} (h : rowNode % 3 = 1) :
    (2 * rowNode + 1) % 3 = 0 := by
  omega

/-- If the row node is a vine, the lifted node after the red shoots feeds green. -/
theorem jointProfile_rowNode_vine_gives_green {rowNode : Nat} (h : rowNode % 3 = 0) :
    (2 * rowNode + 1) % 3 = 1 := by
  omega

/-- A green run from the lifted node: if the lifted node is `2 * 3^greenSteps * d + 1`,
then `greenSteps` green shoots reach `2 * 4^greenSteps * d + 1`. Written without subtraction:
`3^greenSteps * endpoint + 4^greenSteps = 4^greenSteps * start + 3^greenSteps`. -/
theorem greenRun_from_lifted_node (greenSteps d : Nat) :
    3 ^ greenSteps * (2 * 4 ^ greenSteps * d + 1) + 4 ^ greenSteps =
      4 ^ greenSteps * (2 * 3 ^ greenSteps * d + 1) + 3 ^ greenSteps := by
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one]
  have hcomm : 3 ^ greenSteps * (2 * 4 ^ greenSteps * d) =
      4 ^ greenSteps * (2 * 3 ^ greenSteps * d) := by
    ac_rfl
  omega

/-- Four to any power is one more than a multiple of three. -/
theorem four_pow_eq_three_mul_add_one (greenSteps : Nat) :
    ∃ t, 4 ^ greenSteps = 3 * t + 1 := by
  induction greenSteps with
  | zero => exact ⟨0, by decide⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨4 * t + 1, ?_⟩
    rw [Nat.pow_succ, ht]
    omega

/-- The endpoint after the green shoots is a vine when `d % 3 = 1`. -/
theorem greenRun_endpoint_vine_of_mod_one {greenSteps d : Nat} (h : d % 3 = 1) :
    (2 * 4 ^ greenSteps * d + 1) % 3 = 0 := by
  obtain ⟨t, ht⟩ := four_pow_eq_three_mul_add_one greenSteps
  obtain ⟨e, he⟩ : ∃ e, d = 3 * e + 1 := ⟨d / 3, by omega⟩
  rw [ht, he]
  have hexp : 2 * (3 * t + 1) * (3 * e + 1) + 1 = 3 * (6 * t * e + 2 * t + 2 * e + 1) := by
    simp [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    omega
  rw [hexp]
  omega

/-- The endpoint after the green shoots feeds red when `d % 3 = 2`. Together with the
residue `1 mod 8` below, it is then a green-to-red joint. -/
theorem greenRun_endpoint_feeds_red_of_mod_two {greenSteps d : Nat} (h : d % 3 = 2) :
    (2 * 4 ^ greenSteps * d + 1) % 3 = 2 := by
  obtain ⟨t, ht⟩ := four_pow_eq_three_mul_add_one greenSteps
  obtain ⟨e, he⟩ : ∃ e, d = 3 * e + 2 := ⟨d / 3, by omega⟩
  rw [ht, he]
  have hexp : 2 * (3 * t + 1) * (3 * e + 2) + 1 = 3 * (6 * t * e + 4 * t + 2 * e + 1) + 2 := by
    simp [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    omega
  rw [hexp]
  omega

/-- The endpoint after at least one green shoot is `1 mod 8`. -/
theorem greenRun_endpoint_mod_eight {greenSteps d : Nat} (hg : greenSteps ≥ 1) :
    (2 * 4 ^ greenSteps * d + 1) % 8 = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, greenSteps = k + 1 := ⟨greenSteps - 1, by omega⟩
  rw [Nat.pow_succ]
  have hm : 2 * (4 ^ k * 4) * d = 2 * 4 * (4 ^ k * d) := by
    ac_rfl
  omega


/-! ### Reading backward from a green-to-red joint -/

/-- The paired vine of a green-to-red joint, from `greenSteps` incoming green shoots and the
odd part `oddPart` of `joint - 1`. -/
def pairedVineOf (greenSteps oddPart : Nat) : Nat := 3 ^ greenSteps * oddPart

/-- Undoing `greenSteps` green shoots from the joint `1 + 2^(2*greenSteps+extra) * oddPart`
lands on `1 + 2^extra * pairedVine`: the two nodes minus one are related by
`4^greenSteps * (start - 1) = 3^greenSteps * (joint - 1)`. -/
theorem undo_green_segment (greenSteps extra oddPart : Nat) :
    4 ^ greenSteps * (2 ^ extra * pairedVineOf greenSteps oddPart) =
      3 ^ greenSteps * (2 ^ (2 * greenSteps + extra) * oddPart) := by
  unfold pairedVineOf
  have hpow : 2 ^ (2 * greenSteps + extra) = 4 ^ greenSteps * 2 ^ extra := by
    rw [Nat.pow_add, Nat.mul_comm 2 greenSteps, Nat.pow_mul, ← Nat.pow_mul]
    rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul, Nat.mul_comm 2 greenSteps]
  rw [hpow]
  ac_rfl

/-- When the two-adic count is even, `extra = 2`, the node before the green segment is a seed:
`1 + 4 * pairedVine` is `5 mod 8`. -/
theorem undo_green_segment_even_isSeed (pairedVine : Nat) (h : pairedVine % 2 = 1) :
    (1 + 4 * pairedVine) % 8 = 5 := by
  omega

/-- When the two-adic count is odd, `extra = 1`, the node before the green segment is
`1 + 2 * pairedVine`, which is `3 mod 4`, hence reached by a red shoot. -/
theorem undo_green_segment_odd_mod_four (pairedVine : Nat) (h : pairedVine % 2 = 1) :
    (1 + 2 * pairedVine) % 4 = 3 := by
  omega

/-- Undoing `redSteps` red shoots from the last red before the green segment.
If `pairedVine + 1 = 2^redSteps * oddFactor`, the earlier node is `2 * 3^redSteps * oddFactor - 1`,
stated as `(earlier + 1) = 2 * 3^redSteps * oddFactor`. The red-run product identity:
`3^redSteps * (lastRed + 1) = 2^redSteps * (earlier + 1)` with `lastRed + 1 = 2 * (pairedVine + 1)`. -/
theorem undo_red_run_before_green (redSteps oddFactor : Nat) :
    3 ^ redSteps * (2 * (2 ^ redSteps * oddFactor)) =
      2 ^ redSteps * (2 * 3 ^ redSteps * oddFactor) := by
  ac_rfl

/-- The earlier node `2 * 3^redSteps * oddFactor - 1` feeds red when `redSteps ≥ 1`,
because it is `2 mod 3`. -/
theorem earlier_node_feeds_red {redSteps oddFactor : Nat} (hb : redSteps ≥ 1)
    (hc : oddFactor % 2 = 1) :
    (2 * 3 ^ redSteps * oddFactor - 1) % 3 = 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, redSteps = k + 1 := ⟨redSteps - 1, by omega⟩
  have hpos : 1 ≤ 2 * 3 ^ (k + 1) * oddFactor := by
    have : 0 < 3 ^ (k + 1) := Nat.pow_pos (by decide)
    have : 0 < oddFactor := by omega
    exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (by decide) (by assumption)) (by assumption))
  rw [Nat.pow_succ]
  have hm : 2 * (3 ^ k * 3) * oddFactor = 3 * (2 * 3 ^ k * oddFactor) := by ac_rfl
  have hy : 1 ≤ 2 * 3 ^ k * oddFactor := by
    have h3 : 0 < 3 ^ k := Nat.pow_pos (by decide)
    exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (by decide) h3) (by omega))
  have hsub : 2 * (3 ^ k * 3) * oddFactor - 1 = 3 * (2 * 3 ^ k * oddFactor - 1) + 2 := by omega
  rw [hsub]
  omega


/-! ### Green-segment starts and paired shoots -/

/-- A green-segment start feeds green and is `7`, `13` or `19` modulo `24`. -/
def isGreenSegmentStart (node : Nat) : Prop :=
  node % 24 = 7 ∨ node % 24 = 13 ∨ node % 24 = 19

/-- A green-segment start feeds green. -/
theorem greenSegmentStart_feeds_green {node : Nat} (h : isGreenSegmentStart node) :
    node % 3 = 1 := by
  unfold isGreenSegmentStart at h
  omega

/-- A green-segment start is not a green child: it is not `1 mod 8`. -/
theorem greenSegmentStart_not_green_child {node : Nat} (h : isGreenSegmentStart node) :
    node % 8 ≠ 1 := by
  unfold isGreenSegmentStart at h
  omega

/-- The trunk group members `1, 5, 3, 21`, and its two exits `13` and `85`. -/
theorem trunk_group_exits :
    sprout 3 = 13 ∧ sprout 21 = 85 ∧ isGreenSegmentStart 13 ∧ isGreenSegmentStart 85 := by
  unfold sprout isGreenSegmentStart
  decide

/-- Paired shoots, green then red: `3 * 3 * R(G(x)) + 5 = 8 * x`, i.e. `GR(x) = (8x - 5)/9`. -/
theorem green_then_red_pair {node : Nat} (hG : node % 3 = 1)
    (hR : longShootRaw node % 3 = 2) :
    9 * shortShootRaw (longShootRaw node) + 5 = 8 * node := by
  unfold shortShootRaw longShootRaw at *
  have h1 : 3 * ((4 * node - 1) / 3) = 4 * node - 1 := Nat.mul_div_cancel' (by omega)
  have h2 : 3 * ((2 * ((4 * node - 1) / 3) - 1) / 3) = 2 * ((4 * node - 1) / 3) - 1 :=
    Nat.mul_div_cancel' (by omega)
  omega

/-- Paired shoots, red then green: `9 * G(R(x)) + 7 = 8 * x`, i.e. `RG(x) = (8x - 7)/9`. -/
theorem red_then_green_pair {node : Nat} (hR : node % 3 = 2)
    (hG : shortShootRaw node % 3 = 1) :
    9 * longShootRaw (shortShootRaw node) + 7 = 8 * node := by
  unfold shortShootRaw longShootRaw at *
  have h1 : 3 * ((2 * node - 1) / 3) = 2 * node - 1 := Nat.mul_div_cancel' (by omega)
  have h2 : 3 * ((4 * ((2 * node - 1) / 3) - 1) / 3) = 4 * ((2 * node - 1) / 3) - 1 :=
    Nat.mul_div_cancel' (by omega)
  omega

/-- The two paired-shoot images differ by `2/9`: if `9 * gr + 5 = 8 * node` and
`9 * rg + 7 = 8 * node`, then `9 * gr = 9 * rg + 2`. -/
theorem paired_shoot_difference {node gr rg : Nat}
    (hGR : 9 * gr + 5 = 8 * node) (hRG : 9 * rg + 7 = 8 * node) :
    9 * gr = 9 * rg + 2 := by
  omega

/-! ### Period-spacing certificate, integer part -/

/-- The two basis pairs of the period-spacing certificate have determinant `-1`. -/
theorem period_spacing_basis_determinant :
    85137581 * 171928773 + 1 = 272500658 * 53715833 := by
  decide

/-- Example of the seed-445 profile: joint `137`, seed `45`, and the next joint `161`. -/
theorem jointProfile_example_137 :
    jointProfileJoint 5 = 137 ∧ jointProfileSeed 5 = 45 ∧
    shortShootRaw 137 = 91 ∧ longShootRaw 91 = 121 ∧ longShootRaw 121 = 161 := by
  decide

end LeanStructural
