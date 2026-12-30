import DoublingShortfallKnots

/-!
# SegmentShortfallRules

Pure Nat formalization of the segment shortfall rules.
A crest axil arrives by a long shoot and takes a short shoot.
A sinus axil arrives by a short shoot and takes a long shoot.
-/

namespace LeanStructural

/-! ## Powers and parity -/

theorem three_pow_odd (n : Nat) : 3 ^ n % 2 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]

theorem two_pow_mod_three_odd (k : Nat) : 2 ^ (2 * k + 1) % 3 = 2 := by
  rw [Nat.pow_succ, Nat.mul_mod, two_pow_mod_three_even]

/-- An odd factor does not change divisibility by a power of two. -/
theorem two_pow_dvd_of_odd_mul {m a k : Nat} (hm : m % 2 = 1) (h : 2 ^ k ∣ m * a) :
    2 ^ k ∣ a := by
  have hcop : Nat.Coprime (2 ^ k) m := by
    have h2 : Nat.Coprime 2 m := by
      show Nat.gcd 2 m = 1
      rw [Nat.gcd_rec, hm]
      rfl
    exact Nat.Coprime.pow_left k h2
  exact Nat.Coprime.dvd_of_dvd_mul_left hcop h

/-! ## Green runs -/

/-- 'greenRun n b x' : n long shoots lead from b to x. -/
inductive GreenRun : Nat → Nat → Nat → Prop
  | zero (b : Nat) : GreenRun 0 b b
  | succ {n b m x : Nat} : GreenRun n b m → 3 * x + 1 = 4 * m → GreenRun (n + 1) b x

theorem greenRun_equation {n b x : Nat} (hb : 1 ≤ b) (h : GreenRun n b x) :
    3 ^ n * (x - 1) = 4 ^ n * (b - 1) ∧ 1 ≤ x := by
  induction h with
  | zero b => exact ⟨by simp, hb⟩
  | succ hrun hstep ih =>
    obtain ⟨heq, hm1⟩ := ih hb
    rename_i n b m x
    have hx : 1 ≤ x := by omega
    refine ⟨?_, hx⟩
    have hdiff : 3 * (x - 1) = 4 * (m - 1) := by omega
    calc
      3 ^ (n + 1) * (x - 1) = 3 ^ n * (3 * (x - 1)) := by rw [Nat.pow_succ]; ac_rfl
      _ = 3 ^ n * (4 * (m - 1)) := by rw [hdiff]
      _ = 4 * (3 ^ n * (m - 1)) := by ac_rfl
      _ = 4 * (4 ^ n * (b - 1)) := by rw [heq]
      _ = 4 ^ (n + 1) * (b - 1) := by rw [Nat.pow_succ]; ac_rfl

/-- A short-shoot output is 3 modulo 4. -/
theorem short_output_mod_four {p b : Nat} (hp : p % 2 = 1) (hb : b % 2 = 1)
    (h : 3 * b + 1 = 2 * p) : b % 4 = 3 := by
  omega

/-- Hence the output minus one is twice an odd number. -/
theorem short_output_minus_one {b : Nat} (hb : b % 4 = 3) :
    ∃ u, b - 1 = 2 * u ∧ u % 2 = 1 := by
  refine ⟨(b - 1) / 2, ?_, ?_⟩
  · omega
  · omega

/-- An internal green segment of length n ending at x satisfies
    3^n * (x - 1) = 2^(2n+1) * u with u odd, when it starts at a short-shoot output. -/
theorem internal_green_segment_factor {n b x u : Nat} (hb : 1 ≤ b)
    (hrun : GreenRun n b x) (hu : b - 1 = 2 * u) :
    3 ^ n * (x - 1) = 2 ^ (2 * n + 1) * u := by
  obtain ⟨heq, _⟩ := greenRun_equation hb hrun
  rw [heq, hu]
  have h4 : 4 ^ n = 2 ^ (2 * n) := by
    rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul]
  rw [h4]
  rw [Nat.pow_succ]
  ac_rfl

theorem internal_green_segment_dvd {n b x u : Nat} (hb : 1 ≤ b)
    (hrun : GreenRun n b x) (hu : b - 1 = 2 * u) :
    2 ^ (2 * n + 1) ∣ x - 1 := by
  apply two_pow_dvd_of_odd_mul (three_pow_odd n)
  rw [internal_green_segment_factor hb hrun hu]
  exact Nat.dvd_mul_right _ _

/-- If the odd factor stays odd, the power of two is exact. -/
theorem internal_green_segment_not_dvd {n b x u : Nat} (hb : 1 ≤ b)
    (hrun : GreenRun n b x) (hu : b - 1 = 2 * u) (hodd : u % 2 = 1) :
    ¬ 2 ^ (2 * n + 2) ∣ x - 1 := by
  intro hdvd
  have hfac := internal_green_segment_factor hb hrun hu
  have hmul : 2 ^ (2 * n + 2) ∣ 3 ^ n * (x - 1) := Nat.dvd_trans hdvd (Nat.dvd_mul_left _ _)
  rw [hfac] at hmul
  have hu2 : 2 ∣ u := by
    have : 2 ^ (2 * n + 2) = 2 ^ (2 * n + 1) * 2 := by rw [← Nat.pow_succ]
    rw [this] at hmul
    obtain ⟨c, hc⟩ := hmul
    have hpos : 0 < 2 ^ (2 * n + 1) := Nat.pow_pos (by decide)
    have : u = 2 * c := by
      have hc' : 2 ^ (2 * n + 1) * u = 2 ^ (2 * n + 1) * (2 * c) := by
        rw [hc]
        ac_rfl
      exact Nat.eq_of_mul_eq_mul_left hpos hc'
    exact ⟨c, this⟩
  have := Nat.mod_eq_zero_of_dvd hu2
  omega

/-- If a power of two divides x - 1, then x is 1 modulo that power. -/
theorem eq_one_mod_of_dvd_sub_one {x m : Nat} (hx : 1 ≤ x) (h : m ∣ x - 1) :
    x % m = 1 % m := by
  obtain ⟨c, hc⟩ := h
  have : x = m * c + 1 := by omega
  rw [this, Nat.mul_add_mod]

/-- At a reversal, x = 2^d * y + t with y odd and t < 2^d, so x is not 1 modulo 2^(d+1). -/
theorem reversal_not_one_mod {x y d t : Nat} (hy : y % 2 = 1)
    (hx : x = 2 ^ d * y + t) (ht : t < 2 ^ d) (ht1 : 1 ≤ t) :
    x % 2 ^ (d + 1) ≠ 1 := by
  have hres := larger_shortfall_offset_unique hy hx ht
  rw [hres]
  have hp : 0 < 2 ^ d := Nat.pow_pos (by decide)
  have hlt : 2 ^ d + t < 2 ^ (d + 1) := by
    rw [Nat.pow_succ]
    omega
  omega

/-- **Green segment minimum shortfall.**
    If the reversal lands at the end of an internal green segment of length n,
    the shortfall is at least 2n+1. -/
theorem green_segment_shortfall_lower {n b x y d t u : Nat}
    (hb : 1 ≤ b) (hrun : GreenRun n b x) (hu : b - 1 = 2 * u)
    (hy : y % 2 = 1) (hx : x = 2 ^ d * y + t)
    (ht : t < 2 ^ d) (ht1 : 1 ≤ t) :
    2 * n + 1 ≤ d := by
  obtain ⟨_, hx1⟩ := greenRun_equation hb hrun
  by_cases hle : 2 * n + 1 ≤ d
  · exact hle
  · have hdvd : 2 ^ (d + 1) ∣ x - 1 := by
      have hbase := internal_green_segment_dvd hb hrun hu
      exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hbase
    have hone := eq_one_mod_of_dvd_sub_one hx1 hdvd
    have hmod : 1 % 2 ^ (d + 1) = 1 := by
      apply Nat.mod_eq_of_lt
      have : 2 ^ 1 ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      simp
    rw [hmod] at hone
    exact False.elim (reversal_not_one_mod hy hx ht ht1 hone)

/-- At the minimum shortfall 2n+1, the offset is exactly one. -/
theorem green_segment_minimum_offset {n b x y d t u : Nat}
    (hb : 1 ≤ b) (hrun : GreenRun n b x) (hu : b - 1 = 2 * u)
    (_hy : y % 2 = 1) (hx : x = 2 ^ d * y + t)
    (ht : t < 2 ^ d) (hd : d = 2 * n + 1) :
    t = 1 ∧ x = 2 * 4 ^ n * y + 1 := by
  obtain ⟨_, hx1⟩ := greenRun_equation hb hrun
  have hdvd := internal_green_segment_dvd hb hrun hu
  have hone := eq_one_mod_of_dvd_sub_one hx1 hdvd
  have hpow : 2 ^ d = 2 ^ (2 * n + 1) := by rw [hd]
  have hmod : 1 % 2 ^ (2 * n + 1) = 1 := by
    apply Nat.mod_eq_of_lt
    have : 2 ^ 1 ≤ 2 ^ (2 * n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    simp
  rw [hmod] at hone
  have hxmod : x % 2 ^ d = 1 := by rw [hpow]; exact hone
  have htm : t % 2 ^ d = 1 := by
    have : x % 2 ^ d = t % 2 ^ d := by
      rw [hx, Nat.mul_add_mod]
    omega
  have ht' : t = 1 := by
    rw [Nat.mod_eq_of_lt ht] at htm
    exact htm
  refine ⟨ht', ?_⟩
  rw [hx, ht', hpow]
  have h4 : 2 ^ (2 * n + 1) = 2 * 4 ^ n := by
    have : 4 ^ n = 2 ^ (2 * n) := by
      rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul]
    rw [this, Nat.pow_succ]
    ac_rfl
  rw [h4]

/-- At the minimum shortfall, the far node is 5 modulo 6. -/
theorem green_segment_far_node_mod_six {n x y : Nat}
    (hx3 : x % 3 = 2) (hyodd : y % 2 = 1)
    (hx : x = 2 * 4 ^ n * y + 1) : y % 6 = 5 := by
  have h4 : 4 ^ n % 3 = 1 := by
    rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul]
    exact two_pow_mod_three_even n
  have hpow : (2 * 4 ^ n) % 3 = 2 := by
    rw [Nat.mul_mod, h4]
  have hm := congrArg (fun z => z % 3) hx
  rw [Nat.add_mod, Nat.mul_mod, hpow] at hm
  have hy3 : y % 3 = 2 := by omega
  omega

/-! ## Shared red continuations -/

/-- 'redRun k x u' : k short shoots lead from x to u. -/
inductive RedRun : Nat → Nat → Nat → Prop
  | zero (x : Nat) : RedRun 0 x x
  | succ {k x m u : Nat} : RedRun k x m → 3 * u + 1 = 2 * m → RedRun (k + 1) x u

theorem redRun_equation {k x u : Nat} (hx : 1 ≤ x) (h : RedRun k x u) :
    3 ^ k * (u + 1) = 2 ^ k * (x + 1) ∧ 1 ≤ u := by
  induction h with
  | zero x => exact ⟨by simp, hx⟩
  | succ hrun hstep ih =>
    obtain ⟨heq, hm1⟩ := ih hx
    rename_i k x m u
    have hu : 1 ≤ u := by omega
    refine ⟨?_, hu⟩
    have hdiff : 3 * (u + 1) = 2 * (m + 1) := by omega
    calc
      3 ^ (k + 1) * (u + 1) = 3 ^ k * (3 * (u + 1)) := by rw [Nat.pow_succ]; ac_rfl
      _ = 3 ^ k * (2 * (m + 1)) := by rw [hdiff]
      _ = 2 * (3 ^ k * (m + 1)) := by ac_rfl
      _ = 2 * (2 ^ k * (x + 1)) := by rw [heq]
      _ = 2 ^ (k + 1) * (x + 1) := by rw [Nat.pow_succ]; ac_rfl

/-- Shared red continuation identity at the minimum shortfall. -/
theorem shared_red_identity {n k x y u v : Nat}
    (hx1 : 1 ≤ x) (hy1 : 1 ≤ y)
    (hx : x = 2 * 4 ^ n * y + 1)
    (hu : RedRun k x u) (hv : RedRun k y v) :
    3 ^ k * (u + 1) + 2 ^ (k + 1) * (4 ^ n - 1) = 2 * 4 ^ n * (3 ^ k * (v + 1)) := by
  obtain ⟨heu, _⟩ := redRun_equation hx1 hu
  obtain ⟨hev, _⟩ := redRun_equation hy1 hv
  have hxp : x + 1 + 2 * (4 ^ n - 1) = 2 * 4 ^ n * (y + 1) := by
    have h4 : 1 ≤ 4 ^ n := Nat.succ_le_of_lt (Nat.pow_pos (by decide))
    rw [hx]
    rw [Nat.mul_sub, Nat.mul_one]
    have : 2 * 4 ^ n * (y + 1) = 2 * 4 ^ n * y + 2 * 4 ^ n := by
      rw [Nat.mul_add, Nat.mul_one]
    omega
  calc
    3 ^ k * (u + 1) + 2 ^ (k + 1) * (4 ^ n - 1)
        = 2 ^ k * (x + 1) + 2 ^ (k + 1) * (4 ^ n - 1) := by rw [heu]
    _ = 2 ^ k * ((x + 1) + 2 * (4 ^ n - 1)) := by
          rw [Nat.pow_succ, Nat.mul_add, Nat.mul_add]
          simp only [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    _ = 2 ^ k * (2 * 4 ^ n * (y + 1)) := by rw [hxp]
    _ = 2 * 4 ^ n * (2 ^ k * (y + 1)) := by ac_rfl
    _ = 2 * 4 ^ n * (3 ^ k * (v + 1)) := by rw [hev]

/-- Integrality: if both paths take k short shoots, then 3^k divides 4^n - 1. -/
theorem shared_red_divides {n k x y u v : Nat}
    (hx1 : 1 ≤ x) (hy1 : 1 ≤ y)
    (hx : x = 2 * 4 ^ n * y + 1)
    (hu : RedRun k x u) (hv : RedRun k y v) :
    3 ^ k ∣ 4 ^ n - 1 := by
  have hid := shared_red_identity hx1 hy1 hx hu hv
  have hleft : 3 ^ k ∣ 3 ^ k * (u + 1) := Nat.dvd_mul_right _ _
  have hright : 3 ^ k ∣ 2 * 4 ^ n * (3 ^ k * (v + 1)) := by
    exact ⟨2 * 4 ^ n * (v + 1), by ac_rfl⟩
  have hmid : 3 ^ k ∣ 2 ^ (k + 1) * (4 ^ n - 1) := by
    have hsum : 3 ^ k ∣ 3 ^ k * (u + 1) + 2 ^ (k + 1) * (4 ^ n - 1) := by
      rw [hid]
      exact hright
    exact (Nat.dvd_add_iff_right hleft).mpr hsum
  have hcop : Nat.Coprime (3 ^ k) (2 ^ (k + 1)) :=
    Nat.Coprime.pow _ _ (by decide : Nat.Coprime 3 2)
  exact Nat.Coprime.dvd_of_dvd_mul_left hcop hmid

/-! ## The power of three dividing 4^n - 1 -/

/-- 4^(3^m) = 1 + 3^(m+1) * c with c = 1 modulo 3. -/
theorem four_pow_three_pow (m : Nat) :
    ∃ c, 4 ^ (3 ^ m) = 1 + 3 ^ (m + 1) * c ∧ c % 3 = 1 := by
  induction m with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ m ih =>
    obtain ⟨c, hc, hc3⟩ := ih
    refine ⟨c + 3 ^ (m + 1) * c * c + 3 ^ (2 * m + 1) * c * c * c, ?_, ?_⟩
    · have hpow : 4 ^ (3 ^ (m + 1)) = (4 ^ (3 ^ m)) ^ 3 := by
        rw [← Nat.pow_mul, Nat.pow_succ]
      rw [hpow, hc]
      -- (1 + 3^(m+1) c)^3
      have hexp : (1 + 3 ^ (m + 1) * c) ^ 3 =
          1 + 3 * (3 ^ (m + 1) * c) + 3 * (3 ^ (m + 1) * c) * (3 ^ (m + 1) * c) +
            (3 ^ (m + 1) * c) * (3 ^ (m + 1) * c) * (3 ^ (m + 1) * c) := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one,
          Nat.add_assoc, Nat.mul_assoc]
        omega
      rw [hexp]
      have e1 : 3 * (3 ^ (m + 1) * c) = 3 ^ (m + 2) * c := by
        have h : 3 * 3 ^ (m + 1) = 3 ^ (m + 2) := by
          rw [Nat.mul_comm, ← Nat.pow_succ]
        rw [← Nat.mul_assoc, h]
      have e2 : 3 * (3 ^ (m + 1) * c) * (3 ^ (m + 1) * c) =
          3 ^ (m + 2) * (3 ^ (m + 1) * c * c) := by
        rw [e1]
        ac_rfl
      have e3 : (3 ^ (m + 1) * c) * (3 ^ (m + 1) * c) * (3 ^ (m + 1) * c) =
          3 ^ (m + 2) * (3 ^ (2 * m + 1) * c * c * c) := by
        have hp : 3 ^ (m + 1) * 3 ^ (m + 1) * 3 ^ (m + 1) = 3 ^ (m + 2) * 3 ^ (2 * m + 1) := by
          rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
          congr 1
          omega
        calc
          (3 ^ (m + 1) * c) * (3 ^ (m + 1) * c) * (3 ^ (m + 1) * c)
              = (3 ^ (m + 1) * 3 ^ (m + 1) * 3 ^ (m + 1)) * (c * c * c) := by ac_rfl
          _ = (3 ^ (m + 2) * 3 ^ (2 * m + 1)) * (c * c * c) := by rw [hp]
          _ = 3 ^ (m + 2) * (3 ^ (2 * m + 1) * c * c * c) := by ac_rfl
      rw [e2, e1, e3]
      have e2' : 3 ^ (m + 2) * c * (3 ^ (m + 1) * c) = 3 ^ (m + 2) * (3 ^ (m + 1) * c * c) := by
        ac_rfl
      simp only [Nat.mul_add]
      ac_rfl
    · have hdiv : (3 ^ (m + 1) * c * c) % 3 = 0 := by
        have : 3 ∣ 3 ^ (m + 1) * c * c :=
          ⟨3 ^ m * c * c, by rw [Nat.pow_succ]; ac_rfl⟩
        exact Nat.mod_eq_zero_of_dvd this
      have hdiv2 : (3 ^ (2 * m + 1) * c * c * c) % 3 = 0 := by
        have : 3 ∣ 3 ^ (2 * m + 1) * c * c * c :=
          ⟨3 ^ (2 * m) * c * c * c, by rw [show 2 * m + 1 = 2 * m + 1 by rfl, Nat.pow_succ]; ac_rfl⟩
        exact Nat.mod_eq_zero_of_dvd this
      omega

/-- Raising 1 + 3^(m+1) * c to q. -/
theorem one_add_pow_expand (a q : Nat) :
    ∃ w, (1 + a) ^ q = 1 + q * a + a * a * w := by
  induction q with
  | zero => exact ⟨0, by simp⟩
  | succ q ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w + q + a * w, ?_⟩
    rw [Nat.pow_succ, hw]
    simp only [Nat.mul_add, Nat.mul_one, Nat.add_assoc,
      Nat.succ_mul, Nat.mul_comm, Nat.mul_left_comm]
    omega

/-- If 3^m divides n, write n = 3^m * q. -/
theorem four_pow_split {m n q : Nat} (hn : n = 3 ^ m * q) :
    ∃ c w, 4 ^ n = 1 + q * (3 ^ (m + 1) * c) + (3 ^ (m + 1) * c) * (3 ^ (m + 1) * c) * w ∧
      c % 3 = 1 := by
  obtain ⟨c, hc, hc3⟩ := four_pow_three_pow m
  obtain ⟨w, hw⟩ := one_add_pow_expand (3 ^ (m + 1) * c) q
  refine ⟨c, w, ?_, hc3⟩
  rw [hn, Nat.pow_mul, hc, hw]

/-- If 3^(m+1) divides 4^n - 1 and 3^m divides n, then 3 divides n / 3^m.
    Stated without division: if n = 3^m * q and 3^(m+2) divides 4^n - 1, then 3 divides q. -/
theorem three_dvd_quotient_of_four_pow {m n q : Nat} (hn : n = 3 ^ m * q)
    (hdiv : 3 ^ (m + 2) ∣ 4 ^ n - 1) : 3 ∣ q := by
  obtain ⟨c, w, heq, hc3⟩ := four_pow_split hn
  have h4 : 1 ≤ 4 ^ n := Nat.succ_le_of_lt (Nat.pow_pos (by decide))
  have hdiff : 4 ^ n - 1 =
      3 ^ (m + 1) * (q * c) + 3 ^ (m + 1) * (3 ^ (m + 1) * (c * c * w)) := by
    rw [heq]
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    omega
  -- divide by 3^(m+1)
  obtain ⟨z, hz⟩ := hdiv
  have hpos : 0 < 3 ^ (m + 1) := Nat.pow_pos (by decide)
  have hsplit : 3 ^ (m + 2) = 3 ^ (m + 1) * 3 := by
    rw [← Nat.pow_succ]
  rw [hdiff, hsplit] at hz
  have hz' : q * c + 3 ^ (m + 1) * (c * c * w) = 3 * z := by
    have : 3 ^ (m + 1) * (q * c + 3 ^ (m + 1) * (c * c * w)) = 3 ^ (m + 1) * (3 * z) := by
      calc
        3 ^ (m + 1) * (q * c + 3 ^ (m + 1) * (c * c * w))
            = 3 ^ (m + 1) * (q * c) + 3 ^ (m + 1) * (3 ^ (m + 1) * (c * c * w)) := by
              rw [Nat.mul_add]
        _ = 3 ^ (m + 1) * 3 * z := hz
        _ = 3 ^ (m + 1) * (3 * z) := by ac_rfl
    exact Nat.eq_of_mul_eq_mul_left hpos this
  have hmod : (q * c) % 3 = 0 := by
    have : (q * c + 3 ^ (m + 1) * (c * c * w)) % 3 = 0 := by
      rw [hz']
      exact Nat.mul_mod_right _ _ ▸ rfl
    have h3 : (3 ^ (m + 1) * (c * c * w)) % 3 = 0 := by
      apply Nat.mod_eq_zero_of_dvd
      exact ⟨3 ^ m * (c * c * w), by rw [Nat.pow_succ]; ac_rfl⟩
    omega
  have : 3 ∣ q * c := Nat.dvd_of_mod_eq_zero hmod
  have hcop : Nat.Coprime 3 c := by
    show Nat.gcd 3 c = 1
    rw [Nat.gcd_rec, hc3]
    rfl
  exact Nat.Coprime.dvd_of_dvd_mul_right hcop this

/-- If 3^k divides 4^n - 1 and k ≥ 1, then 3^(k-1) divides n. -/
theorem three_pow_dvd_length_of_shared_red {k n : Nat} (hk : 1 ≤ k)
    (hdiv : 3 ^ k ∣ 4 ^ n - 1) : 3 ^ (k - 1) ∣ n := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact ⟨n, by simp⟩
    | succ k =>
      have ih' : 3 ^ (k + 1 - 1) ∣ n := by
        apply ih (by omega)
        exact Nat.dvd_trans (Nat.pow_dvd_pow 3 (by omega)) hdiv
      have hkn : 3 ^ k ∣ n := by
        simpa using ih'
      obtain ⟨q, hq⟩ := hkn
      have hq3 : 3 ∣ q := by
        apply three_dvd_quotient_of_four_pow (m := k) (n := n) (q := q) hq
        -- 3^(k+2) divides 4^n - 1, and succ (succ k) = k+2
        simpa using hdiv
      obtain ⟨r, hr⟩ := hq3
      refine ⟨r, ?_⟩
      rw [hq, hr]
      rw [show k + 1 + 1 - 1 = k + 1 by omega, Nat.pow_succ]
      ac_rfl

/-- The quotient (4^n - 1) / 3^k is congruent to n / 3^(k-1) modulo 3. -/
theorem four_pow_quotient_mod_three {k n q g : Nat} (hk : 1 ≤ k)
    (hn : n = 3 ^ (k - 1) * q)
    (hg : 4 ^ n - 1 = 3 ^ k * g) :
    g % 3 = q % 3 := by
  obtain ⟨c, w, heq, hc3⟩ := four_pow_split (m := k - 1) (n := n) (q := q) hn
  have hdiff : 4 ^ n - 1 =
      3 ^ k * (q * c) + 3 ^ k * (3 ^ k * (c * c * w)) := by
    have hk' : k - 1 + 1 = k := by omega
    rw [heq, hk']
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    omega
  rw [hg] at hdiff
  have hpos : 0 < 3 ^ k := Nat.pow_pos (by decide)
  have hg' : g = q * c + 3 ^ k * (c * c * w) := by
    have : 3 ^ k * g = 3 ^ k * (q * c + 3 ^ k * (c * c * w)) := by
      rw [hdiff, Nat.mul_add]
    exact Nat.eq_of_mul_eq_mul_left hpos this
  rw [hg', Nat.add_mod, Nat.mul_mod, hc3]
  have h3 : (3 ^ k * (c * c * w)) % 3 = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    exact ⟨3 ^ (k - 1) * (c * c * w), by
      have : 3 ^ k = 3 ^ (k - 1) * 3 := by
        rw [← Nat.pow_succ]
        congr 1
        omega
      rw [this]
      ac_rfl⟩
  omega

theorem two_pow_mod_three_sign (k : Nat) :
    2 ^ k % 3 = if k % 2 = 0 then 1 else 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]
    by_cases hk : k % 2 = 0
    · have : (k + 1) % 2 = 1 := by omega
      simp [hk, this]
    · have hk1 : k % 2 = 1 := by omega
      have : (k + 1) % 2 = 0 := by omega
      simp [hk, this]

/-- **Endpoint rule after k shared short shoots.** -/
theorem shared_red_endpoint_rule {n k x y u v q g : Nat}
    (hk : 1 ≤ k) (hx1 : 1 ≤ x) (hy1 : 1 ≤ y)
    (hx : x = 2 * 4 ^ n * y + 1)
    (hu : RedRun k x u) (hv : RedRun k y v)
    (hn : n = 3 ^ (k - 1) * q)
    (hg : 4 ^ n - 1 = 3 ^ k * g) :
    (u + v + 3 * q) % 3 = (1 + (if k % 2 = 0 then q else 2 * q)) % 3 := by
  have hid := shared_red_identity hx1 hy1 hx hu hv
  rw [hg] at hid
  have hcancel : u + 1 + 2 ^ (k + 1) * g = 2 * 4 ^ n * (v + 1) := by
    have hpos : 0 < 3 ^ k := Nat.pow_pos (by decide)
    have : 3 ^ k * (u + 1 + 2 ^ (k + 1) * g) = 3 ^ k * (2 * 4 ^ n * (v + 1)) := by
      calc
        3 ^ k * (u + 1 + 2 ^ (k + 1) * g)
            = 3 ^ k * (u + 1) + 2 ^ (k + 1) * (3 ^ k * g) := by
              rw [Nat.mul_add]
              ac_rfl
        _ = 2 * 4 ^ n * (3 ^ k * (v + 1)) := hid
        _ = 3 ^ k * (2 * 4 ^ n * (v + 1)) := by ac_rfl
    exact Nat.eq_of_mul_eq_mul_left hpos this
  have hgq := four_pow_quotient_mod_three hk hn hg
  have h4 : 4 ^ n % 3 = 1 := by
    rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul]
    exact two_pow_mod_three_even n
  have hmod := congrArg (fun z => z % 3) hcancel
  have hL : (u + 1 + 2 ^ (k + 1) * g) % 3 = ((u + 1) % 3 + (2 ^ (k + 1) % 3) * (g % 3) % 3) % 3 := by
    rw [Nat.add_mod, Nat.mul_mod]
  have hR : (2 * 4 ^ n * (v + 1)) % 3 = (2 * ((v + 1) % 3)) % 3 := by
    rw [Nat.mul_mod (2 * 4 ^ n) (v + 1) 3, Nat.mul_mod 2 (4 ^ n) 3, h4]
  rw [hL, hR] at hmod
  have hsign := two_pow_mod_three_sign (k + 1)
  -- finish by cases on parity of k
  by_cases hke : k % 2 = 0
  · have hodd : (k + 1) % 2 = 1 := by omega
    rw [hsign] at hmod
    simp [hke, hodd] at hmod ⊢
    omega
  · have hke1 : k % 2 = 1 := by omega
    have heven : (k + 1) % 2 = 0 := by omega
    rw [hsign] at hmod
    simp [hke, heven] at hmod ⊢
    omega

/-! ## Red segments ending at a sinus -/

theorem long_output_plus_one {p b : Nat} (hp : p % 2 = 1) (h : 3 * b + 1 = 4 * p) :
    ∃ u, b + 1 = 2 * u ∧ u % 4 = 1 := by
  have hb8 : b % 8 = 1 := combined_two_output_mod_eight (by simpa using h) hp
  refine ⟨(b + 1) / 2, by omega, by omega⟩

theorem internal_red_segment_factor {r b x u : Nat} (hb : 1 ≤ b)
    (hrun : RedRun r b x) (hu : b + 1 = 2 * u) :
    3 ^ r * (x + 1) = 2 ^ (r + 1) * u := by
  obtain ⟨heq, _⟩ := redRun_equation hb hrun
  rw [heq, hu, Nat.pow_succ]
  ac_rfl

theorem three_pow_mod_four (r : Nat) : 3 ^ r % 4 = if r % 2 = 0 then 1 else 3 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]
    by_cases hr : r % 2 = 0
    · have : (r + 1) % 2 = 1 := by omega
      simp [hr, this]
    · have hr1 : r % 2 = 1 := by omega
      have : (r + 1) % 2 = 0 := by omega
      simp [hr, this]

theorem internal_red_segment_odd_part {r b x u : Nat} (hb : 1 ≤ b)
    (hrun : RedRun r b x) (hu : b + 1 = 2 * u) (hu4 : u % 4 = 1) :
    ∃ w, x + 1 = 2 ^ (r + 1) * w ∧ w % 2 = 1 ∧
      (if r % 2 = 0 then w % 4 = 1 else w % 4 = 3) := by
  have hfac := internal_red_segment_factor hb hrun hu
  obtain ⟨w, hw⟩ : 2 ^ (r + 1) ∣ x + 1 := by
    apply two_pow_dvd_of_odd_mul (three_pow_odd r)
    rw [hfac]
    exact Nat.dvd_mul_right _ _
  refine ⟨w, hw, ?_, ?_⟩
  · have hpos : 0 < 2 ^ (r + 1) := Nat.pow_pos (by decide)
    have hmul : 3 ^ r * w = u := by
      have : 2 ^ (r + 1) * (3 ^ r * w) = 2 ^ (r + 1) * u := by
        calc
          2 ^ (r + 1) * (3 ^ r * w) = 3 ^ r * (2 ^ (r + 1) * w) := by ac_rfl
          _ = 3 ^ r * (x + 1) := by rw [hw]
          _ = 2 ^ (r + 1) * u := hfac
      exact Nat.eq_of_mul_eq_mul_left hpos this
    have huodd : u % 2 = 1 := by omega
    have := congrArg (fun z => z % 2) hmul
    rw [Nat.mul_mod, three_pow_odd, huodd] at this
    omega
  · have hpos : 0 < 2 ^ (r + 1) := Nat.pow_pos (by decide)
    have hmul : 3 ^ r * w = u := by
      have : 2 ^ (r + 1) * (3 ^ r * w) = 2 ^ (r + 1) * u := by
        calc
          2 ^ (r + 1) * (3 ^ r * w) = 3 ^ r * (2 ^ (r + 1) * w) := by ac_rfl
          _ = 3 ^ r * (x + 1) := by rw [hw]
          _ = 2 ^ (r + 1) * u := hfac
      exact Nat.eq_of_mul_eq_mul_left hpos this
    have hmod := congrArg (fun z => z % 4) hmul
    rw [Nat.mul_mod, three_pow_mod_four, hu4] at hmod
    by_cases hr : r % 2 = 0
    · simp [hr] at hmod ⊢
      omega
    · simp [hr] at hmod ⊢
      omega

/-- The reversal bound gives t + 1 < 2^(d-1). -/
theorem reversal_offset_plus_one_bound {d t : Nat} (hd : 3 ≤ d)
    (hb : 3 * t + 1 < 2 ^ d) : t + 1 < 2 ^ (d - 1) := by
  have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
    rw [← Nat.pow_succ']
    congr 1
    omega
  rw [hpow] at hb
  have hfour : 4 ≤ 2 ^ (d - 1) := by
    have hle : 2 ^ 2 ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using hle
  omega

/-- **Red segment minimum shortfall.** -/
theorem red_segment_shortfall_lower {r b x y d t u : Nat}
    (hb : 1 ≤ b) (hrun : RedRun r b x) (hu : b + 1 = 2 * u) (hu4 : u % 4 = 1)
    (hx3 : x % 3 = 1)
    (hyodd : y % 2 = 1) (hynv : y % 3 ≠ 0)
    (hx : x = 2 ^ d * y + t) (htlt : t < 2 ^ d)
    (ht1 : 1 ≤ t) (htodd : t % 2 = 1) (hbound : 3 * t + 1 < 2 ^ d) (hd3 : 3 ≤ d) :
    r + 5 ≤ d := by
  obtain ⟨w, hw, hwodd, hw4⟩ := internal_red_segment_odd_part hb hrun hu hu4
  have htp := reversal_offset_plus_one_bound hd3 hbound
  -- d ≥ r+3
  have hdlow : r + 3 ≤ d := by
    by_cases h : r + 3 ≤ d
    · exact h
    · -- t+1 is divisible by 2^(r+1) only if ...
      have hx1 : x + 1 = 2 ^ d * y + (t + 1) := by omega
      by_cases hsmall : d ≤ r + 1
      · have hdvd : 2 ^ d ∣ x + 1 :=
          Nat.dvd_trans (Nat.pow_dvd_pow 2 hsmall) ⟨w, hw⟩
        have hdvd' : 2 ^ d ∣ t + 1 := by
          obtain ⟨c, hc⟩ := hdvd
          refine ⟨c - y, ?_⟩
          have : t + 1 = 2 ^ d * c - 2 ^ d * y := by omega
          rw [this, ← Nat.mul_sub]
        have hpos : 0 < t + 1 := by omega
        have hle : 2 ^ d ≤ t + 1 := Nat.le_of_dvd hpos hdvd'
        have : t + 1 < 2 ^ d := by
          have : 2 ^ (d - 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        omega
      · -- d = r+2
        have hd : d = r + 2 := by omega
        have hx1 : x + 1 = 2 ^ (r + 2) * y + (t + 1) := by rw [← hd]; omega
        have hpow : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by
          rw [show r + 2 = (r + 1) + 1 by omega, Nat.pow_succ]
          ac_rfl
        -- t+1 < 2^(d-1) = 2^(r+1)
        have htlt' : t + 1 < 2 ^ (r + 1) := by
          have : d - 1 = r + 1 := by omega
          rwa [this] at htp
        have hdvd : 2 ^ (r + 1) ∣ t + 1 := by
          have hxdiv : 2 ^ (r + 1) ∣ x + 1 := ⟨w, hw⟩
          have hyd : 2 ^ (r + 1) ∣ 2 ^ (r + 2) * y := by
            rw [hpow]
            exact ⟨2 * y, by ac_rfl⟩
          have := Nat.dvd_sub hxdiv hyd
          -- x+1 - 2^(r+2) y = t+1
          have hsub : x + 1 - 2 ^ (r + 2) * y = t + 1 := by omega
          rwa [hsub] at this
        have hpos : 0 < t + 1 := by omega
        have := Nat.le_of_dvd hpos hdvd
        omega
  -- now d ≥ r+3, so w ≡ t+1 divided by 2^(r+1), and w mod 4 equals that
  have hdivt : 2 ^ (r + 1) ∣ t + 1 := by
    have hxdiv : 2 ^ (r + 1) ∣ x + 1 := ⟨w, hw⟩
    have hyd : 2 ^ (r + 1) ∣ 2 ^ d * y := by
      have : 2 ^ d = 2 ^ (r + 1) * 2 ^ (d - (r + 1)) := by
        rw [← Nat.pow_add]
        congr 1
        omega
      rw [this]
      exact ⟨2 ^ (d - (r + 1)) * y, by ac_rfl⟩
    have hsub : x + 1 - 2 ^ d * y = t + 1 := by omega
    have := Nat.dvd_sub hxdiv hyd
    rwa [hsub] at this
  obtain ⟨z, hz⟩ := hdivt
  have hzw : w % 4 = z % 4 := by
    have hx1 : x + 1 = 2 ^ d * y + (t + 1) := by omega
    rw [hw, hz] at hx1
    have hpow : 2 ^ d = 2 ^ (r + 1) * 2 ^ (d - (r + 1)) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    have hexp : 2 ≤ d - (r + 1) := by omega
    have hfour : 4 ∣ 2 ^ (d - (r + 1)) := by
      have : 2 ^ 2 ∣ 2 ^ (d - (r + 1)) := Nat.pow_dvd_pow 2 hexp
      simpa using this
    have hpos : 0 < 2 ^ (r + 1) := Nat.pow_pos (by decide)
    have hwz : w = 2 ^ (d - (r + 1)) * y + z := by
      have : 2 ^ (r + 1) * w = 2 ^ (r + 1) * (2 ^ (d - (r + 1)) * y + z) := by
        rw [hx1, hpow, Nat.mul_add]
        ac_rfl
      exact Nat.eq_of_mul_eq_mul_left hpos this
    rw [hwz, Nat.add_mod]
    have : (2 ^ (d - (r + 1)) * y) % 4 = 0 := by
      apply Nat.mod_eq_zero_of_dvd
      exact Nat.dvd_trans hfour (Nat.dvd_mul_right _ _)
    omega
  have hodd_w : w % 2 = 1 := hwodd
  have hzodd : z % 2 = 1 := by omega
  have hzpos : 1 ≤ z := by omega
  have hzmin : (r % 2 = 1 ∧ 3 ≤ z) ∨ (r % 2 = 0 ∧ 5 ≤ z) := by
    by_cases hr : r % 2 = 0
    · right
      refine ⟨hr, ?_⟩
      have hw1 : w % 4 = 1 := by simpa [hr] using hw4
      have hz4 : z % 4 = 1 := by omega
      by_cases hz1 : z = 1
      · -- t = 2^(r+1) - 1, so x + 1 = 2^d * y + 2^(r+1)
        have ht : t + 1 = 2 ^ (r + 1) := by rw [hz, hz1, Nat.mul_one]
        have hx1 : x + 1 = 2 ^ d * y + 2 ^ (r + 1) := by omega
        have hmod := congrArg (fun q => q % 3) hx1
        have hxmod : (x + 1) % 3 = 2 := by omega
        rw [hxmod, Nat.add_mod, Nat.mul_mod] at hmod
        have hpowodd : 2 ^ (r + 1) % 3 = 2 := by
          have : r % 2 = 0 := hr
          -- r even, r+1 odd
          have : (r + 1) % 2 = 1 := by omega
          rw [show r + 1 = 2 * (r / 2) + 1 by omega]
          exact two_pow_mod_three_odd _
        have hyd : (2 ^ d * y) % 3 = 0 := by
          omega
        have h2d : 2 ^ d % 3 ≠ 0 := by
          have := two_pow_mod_three_sign d
          split at this <;> omega
        have : y % 3 = 0 := by
          have hmul := Nat.mul_mod (2 ^ d) y 3
          rw [hyd] at hmul
          -- product 0 mod 3 and 2^d not 0
          have hcases : 2 ^ d % 3 = 1 ∨ 2 ^ d % 3 = 2 := by omega
          rcases hcases with h | h <;> rw [h] at hmul <;> omega
        exact False.elim (hynv this)
      · omega
    · left
      have hr1 : r % 2 = 1 := by omega
      refine ⟨hr1, ?_⟩
      have hw3 : w % 4 = 3 := by simpa [hr] using hw4
      omega
  -- now use 3*t+1 < 2^d
  have htform : t + 1 = 2 ^ (r + 1) * z := hz
  by_cases hge : r + 5 ≤ d
  · exact hge
  · have hd4 : d = r + 3 ∨ d = r + 4 := by omega
    have hpowle : 2 ^ d ≤ 2 ^ (r + 4) := Nat.pow_le_pow_right (by decide) (by omega)
    have hbig : 2 ^ (r + 4) = 8 * 2 ^ (r + 1) := by
      rw [show r + 4 = (r + 1) + 3 by omega, Nat.pow_add]
      ac_rfl
    rcases hzmin with ⟨_, hz3⟩ | ⟨_, hz5⟩
    · have hzmul : 3 * 2 ^ (r + 1) ≤ z * 2 ^ (r + 1) := Nat.mul_le_mul_right _ hz3
      have hcomm : z * 2 ^ (r + 1) = 2 ^ (r + 1) * z := Nat.mul_comm _ _
      have hlow : 3 * 2 ^ (r + 1) ≤ t + 1 := by omega
      have hbound' : 3 * (t + 1) < 2 ^ d + 2 := by omega
      have h9 : 9 * 2 ^ (r + 1) ≤ 3 * (t + 1) := by omega
      have h8 : 2 ^ d ≤ 8 * 2 ^ (r + 1) := by omega
      have hpos : 1 ≤ 2 ^ (r + 1) := Nat.succ_le_of_lt (Nat.pow_pos (by decide))
      omega
    · have hzmul : 5 * 2 ^ (r + 1) ≤ z * 2 ^ (r + 1) := Nat.mul_le_mul_right _ hz5
      have hcomm : z * 2 ^ (r + 1) = 2 ^ (r + 1) * z := Nat.mul_comm _ _
      have hlow : 5 * 2 ^ (r + 1) ≤ t + 1 := by omega
      have h15 : 15 * 2 ^ (r + 1) ≤ 3 * (t + 1) := by omega
      have h8 : 2 ^ d ≤ 8 * 2 ^ (r + 1) := by omega
      have hpos : 1 ≤ 2 ^ (r + 1) := Nat.succ_le_of_lt (Nat.pow_pos (by decide))
      omega

/-! ## The surviving cut of the shared beginning G R G G R G G -/

/-- At shortfall five, x = 32y + 1, one short shoot gives R(x) = 32 R(y) + 11. -/
theorem survivor_red_relation {x y rx ry : Nat}
    (hx : x = 32 * y + 1)
    (hrx : 3 * rx + 1 = 2 * x)
    (hry : 3 * ry + 1 = 2 * y) :
    rx = 32 * ry + 11 := by
  omega

/-- If the far short shoot lands on a vine, the near short shoot is 2 modulo 3,
    so the near path must continue with a short shoot. -/
theorem survivor_near_continues_red {x y rx ry : Nat}
    (hx : x = 32 * y + 1)
    (hrx : 3 * rx + 1 = 2 * x)
    (hry : 3 * ry + 1 = 2 * y)
    (hvine : ry % 3 = 0) :
    rx % 3 = 2 := by
  have := survivor_red_relation hx hrx hry
  omega

/-- The near limb takes a long shoot, which needs residue 1, so the cut fails. -/
theorem survivor_cut_excluded {x y rx ry : Nat}
    (hx : x = 32 * y + 1)
    (hrx : 3 * rx + 1 = 2 * x)
    (hry : 3 * ry + 1 = 2 * y)
    (hvine : ry % 3 = 0)
    (hgreen : rx % 3 = 1) : False := by
  have := survivor_near_continues_red hx hrx hry hvine
  omega

/-! ## One shared short shoot -/

/-- After one shared short shoot, the residues sum to 2 - n modulo 3,
    written as u + v + n ≡ 1 modulo 3. -/
theorem one_shared_red_sum {n x y u v g : Nat}
    (hx1 : 1 ≤ x) (hy1 : 1 ≤ y)
    (hx : x = 2 * 4 ^ n * y + 1)
    (hu : RedRun 1 x u) (hv : RedRun 1 y v)
    (hg : 4 ^ n - 1 = 3 * g) :
    (u + v + n) % 3 = 1 := by
  have h := shared_red_endpoint_rule (n := n) (k := 1) (q := n) (g := g)
    (by decide) hx1 hy1 hx hu hv (by simp) (by simpa using hg)
  have h' : (u + v) % 3 = (1 + 2 * n) % 3 := by simpa using h
  omega

end LeanStructural
