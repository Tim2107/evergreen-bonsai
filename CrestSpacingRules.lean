import SegmentShortfallRules

/-!
# CrestSpacingRules

Divisibility forced by shared greens before two nodes and shared reds after them.
The size comparison that turns this spacing into an exclusion uses published bounds,
which stay outside this module.
-/

namespace LeanStructural

theorem green_run_dvd_sub_one {a b x : Nat} (hb : 1 ≤ b) (hrun : GreenRun a b x) :
    2 ^ (2 * a) ∣ x - 1 := by
  obtain ⟨heq, _⟩ := greenRun_equation hb hrun
  apply two_pow_dvd_of_odd_mul (three_pow_odd a)
  rw [heq]
  have h4 : 4 ^ a = 2 ^ (2 * a) := by
    rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul]
  rw [h4]
  exact Nat.dvd_mul_right _ _

/-- If the incoming run starts at a short-shoot output, one extra factor of two appears. -/
theorem crest_incoming_dvd {a b x u : Nat} (hb : 1 ≤ b)
    (hrun : GreenRun a b x) (hu : b - 1 = 2 * u) :
    2 * 4 ^ a ∣ x - 1 := by
  have h := internal_green_segment_dvd hb hrun hu
  have hpow : 2 ^ (2 * a + 1) = 2 * 4 ^ a := by
    have h4 : 4 ^ a = 2 ^ (2 * a) := by
      rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul]
    rw [h4, Nat.pow_succ]
    ac_rfl
  rwa [hpow] at h

theorem red_run_dvd_plus_one {k b x : Nat} (hb : 1 ≤ b)
    (hrun : RedRun k b x) : 3 ^ k * (x + 1) = 2 ^ k * (b + 1) :=
  (redRun_equation hb hrun).1

/-- If the outgoing red run is followed by a long shoot, or the node after the run
    is a long-shoot node, we only need the run itself. The factor 2 comes from the
    start of an internal red run. For a crest, the outgoing run starts at the crest,
    and x is 2 modulo 3, so x+1 is divisible by 3 but not necessarily by 2.
    The factor 2 in 2 * 3^b comes from x being odd: x+1 is even. -/
theorem odd_plus_one_even {x : Nat} (hx : x % 2 = 1) : 2 ∣ x + 1 := by
  refine ⟨(x + 1) / 2, by omega⟩

theorem crest_outgoing_dvd {b k x : Nat} (hxodd : x % 2 = 1)
    (hrun : RedRun k x b) : 2 * 3 ^ k ∣ x + 1 := by
  obtain ⟨heq, _⟩ := redRun_equation (by omega : 1 ≤ x) hrun
  -- 3^k (b+1) = 2^k (x+1). Not directly.
  -- x odd implies x+1 even.
  have h2 : 2 ∣ x + 1 := odd_plus_one_even hxodd
  have h3 : 3 ^ k ∣ x + 1 := by
    -- from the run: each red divides x+1 by... 
    -- 3^k (end+1) = 2^k (x+1), so 3^k divides 2^k (x+1), hence divides x+1.
    have hdvd : 3 ^ k ∣ 2 ^ k * (x + 1) := ⟨b + 1, heq.symm⟩
    have hcop : Nat.Coprime (3 ^ k) (2 ^ k) := Nat.Coprime.pow _ _ (by decide : Nat.Coprime 3 2)
    exact Nat.Coprime.dvd_of_dvd_mul_left hcop hdvd
  obtain ⟨p, hp⟩ := h2
  obtain ⟨q, hq⟩ := h3
  -- combine
  have hcop : Nat.Coprime 2 (3 ^ k) := by
    have h : Nat.Coprime 2 3 := by decide
    exact Nat.Coprime.pow_right k h
  have h3p : 3 ^ k ∣ 2 * p := by
    rw [← hp]
    exact ⟨q, hq⟩
  obtain ⟨r, hr⟩ := Nat.Coprime.dvd_of_dvd_mul_left hcop.symm h3p
  refine ⟨r, ?_⟩
  rw [hp, hr]
  ac_rfl

theorem dvd_sub_of_dvd_sub_one {m x y : Nat} (_hx : 1 ≤ x) (_hy : 1 ≤ y)
    (hxle : y ≤ x) (h1 : m ∣ x - 1) (h2 : m ∣ y - 1) : m ∣ x - y := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  refine ⟨a - b, ?_⟩
  have : x - y = (x - 1) - (y - 1) := by omega
  rw [this, ha, hb, ← Nat.mul_sub]

theorem dvd_sub_of_dvd_plus_one {m x y : Nat} (hxle : y ≤ x)
    (h1 : m ∣ x + 1) (h2 : m ∣ y + 1) : m ∣ x - y := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  refine ⟨a - b, ?_⟩
  have : x - y = (x + 1) - (y + 1) := by omega
  rw [this, ha, hb, ← Nat.mul_sub]

/-- **Shared greens and shared reds separate two nodes.** -/
theorem crest_spacing {a k x y bx by_ brx bry ux uy : Nat}
    (hbx : 1 ≤ bx) (hby : 1 ≤ by_)
    (hgx : GreenRun a bx x) (hgy : GreenRun a by_ y)
    (hux : bx - 1 = 2 * ux) (huy : by_ - 1 = 2 * uy)
    (hxodd : x % 2 = 1) (hyodd : y % 2 = 1)
    (hrx : RedRun k x brx) (hry : RedRun k y bry)
    (hx1 : 1 ≤ x) (hy1 : 1 ≤ y) :
    2 * 4 ^ a * 3 ^ k ∣ x - y ∨ 2 * 4 ^ a * 3 ^ k ∣ y - x := by
  have hgx' := crest_incoming_dvd hbx hgx hux
  have hgy' := crest_incoming_dvd hby hgy huy
  have hrx' := crest_outgoing_dvd hxodd hrx
  have hry' := crest_outgoing_dvd hyodd hry
  have hcop : Nat.Coprime (4 ^ a) (3 ^ k) := by
    have h43 : Nat.Coprime 4 3 := by decide
    exact Nat.Coprime.pow _ _ h43
  by_cases hle : y ≤ x
  · left
    have hdvd2 : 2 * 4 ^ a ∣ x - y := dvd_sub_of_dvd_sub_one hx1 hy1 hle hgx' hgy'
    have hdvd3 : 2 * 3 ^ k ∣ x - y := dvd_sub_of_dvd_plus_one hle hrx' hry'
    -- lcm
    obtain ⟨p, hp⟩ := hdvd2
    -- 2 * 3^k divides 2 * 4^a * p
    have hdiv : 3 ^ k ∣ 4 ^ a * p := by
      obtain ⟨q, hq⟩ := hdvd3
      have : 2 * (3 ^ k * q) = 2 * (4 ^ a * p) := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← hq, ← hp]
      have := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) this
      exact ⟨q, this.symm⟩
    obtain ⟨r, hr⟩ := Nat.Coprime.dvd_of_dvd_mul_left hcop.symm hdiv
    refine ⟨r, ?_⟩
    rw [hp, hr]
    ac_rfl
  · right
    have hle' : x ≤ y := by omega
    have hdvd2 : 2 * 4 ^ a ∣ y - x := dvd_sub_of_dvd_sub_one hy1 hx1 hle' hgy' hgx'
    have hdvd3 : 2 * 3 ^ k ∣ y - x := dvd_sub_of_dvd_plus_one hle' hry' hrx'
    obtain ⟨p, hp⟩ := hdvd2
    have hdiv : 3 ^ k ∣ 4 ^ a * p := by
      obtain ⟨q, hq⟩ := hdvd3
      have : 2 * (3 ^ k * q) = 2 * (4 ^ a * p) := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← hq, ← hp]
      have := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) this
      exact ⟨q, this.symm⟩
    obtain ⟨r, hr⟩ := Nat.Coprime.dvd_of_dvd_mul_left hcop.symm hdiv
    refine ⟨r, ?_⟩
    rw [hp, hr]
    ac_rfl

theorem crest_example_864 : 2 * 4 ^ 2 * 3 ^ 3 = 864 := by decide

/-- The nine-shoot pair reverses the comparison 2y - x, from positive 3 to negative 5. -/
theorem nine_shoot_reversal_witness :
    2 * 10853 - 21703 = 3 ∧ 2 * 4513 = 9031 - 5 := by
  decide

end LeanStructural
