/-!
# SisterLineageProofs

General arithmetic for the surviving horizon factors, the closing-sister test,
the shared factor of consecutive branching parents, the collar-stand chains,
and the repeated-row rule.
-/

namespace LeanStructural
namespace SisterLineageProofs

/-! ## Surviving horizon factors -/

def horizonBase (h : Nat) : Nat := 4 ^ (3 ^ h)

def newHorizonFactor (h : Nat) : Nat :=
  (horizonBase h * horizonBase h + horizonBase h + 1) / 3

def horizonProduct : Nat → Nat
  | 0 => 1
  | h + 1 => horizonProduct h * newHorizonFactor h

theorem four_pow_mod_three (m : Nat) : 4 ^ m % 3 = 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]

theorem horizon_base_mod_three (h : Nat) : horizonBase h % 3 = 1 :=
  four_pow_mod_three _

theorem four_cubed_mod_nine : 4 ^ 3 % 9 = 1 := by decide

theorem four_three_mul_mod_nine (m : Nat) (hm : 1 ≤ m) : 4 ^ (3 * m) % 9 = 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => decide
    | succ m =>
      have ih' : 4 ^ (3 * (m + 1)) % 9 = 1 := ih (by omega)
      have hs : 3 * (m + 2) = 3 * (m + 1) + 3 := by omega
      rw [hs, Nat.pow_add, Nat.mul_mod, ih']

theorem horizon_base_mod_nine_of_pos (h : Nat) (hh : 1 ≤ h) : horizonBase h % 9 = 1 := by
  have hpow : 3 ^ h = 3 * 3 ^ (h - 1) := by
    cases h with
    | zero => omega
    | succ h =>
      simp [Nat.pow_succ, Nat.mul_comm]
  have hm : 1 ≤ 3 ^ (h - 1) := Nat.succ_le_of_lt (Nat.pow_pos (by decide))
  unfold horizonBase
  rw [hpow]
  exact four_three_mul_mod_nine _ hm

theorem horizon_base_zero_mod_nine : horizonBase 0 % 9 = 4 := by decide

theorem cube_sum_mod_nine_of_one (z : Nat) (hz : z % 9 = 1) :
    (z * z + z + 1) % 9 = 3 := by
  have h1 : (z * z) % 9 = 1 := by rw [Nat.mul_mod, hz]
  omega

theorem cube_sum_mod_nine_of_four (z : Nat) (hz : z % 9 = 4) :
    (z * z + z + 1) % 9 = 3 := by
  have h1 : (z * z) % 9 = 7 := by rw [Nat.mul_mod, hz]
  omega

theorem div_three_mod_three_of_nine (n : Nat) (h : n % 9 = 3) : (n / 3) % 3 = 1 := by
  have := Nat.div_add_mod n 9
  omega

theorem three_dvd_cube_sum (z : Nat) (hz : z % 3 = 1) : 3 ∣ z * z + z + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero]
  have h1 : (z * z) % 3 = 1 := by rw [Nat.mul_mod, hz]
  omega

theorem new_horizon_factor_mod_three (h : Nat) : newHorizonFactor h % 3 = 1 := by
  unfold newHorizonFactor
  apply div_three_mod_three_of_nine
  cases h with
  | zero =>
    exact cube_sum_mod_nine_of_four _ horizon_base_zero_mod_nine
  | succ h =>
    exact cube_sum_mod_nine_of_one _ (horizon_base_mod_nine_of_pos (h + 1) (by omega))

theorem new_horizon_factor_mul (h : Nat) :
    3 * newHorizonFactor h = horizonBase h * horizonBase h + horizonBase h + 1 := by
  unfold newHorizonFactor
  exact Nat.mul_div_cancel' (three_dvd_cube_sum _ (horizon_base_mod_three h))

theorem coprime_three_of_mod_one (f : Nat) (hf : f % 3 = 1) : Nat.gcd f 3 = 1 := by
  have hd : Nat.gcd f 3 ∣ 3 := Nat.gcd_dvd_right f 3
  have hf' : Nat.gcd f 3 ∣ f := Nat.gcd_dvd_left f 3
  have hle : Nat.gcd f 3 ≤ 3 := Nat.le_of_dvd (by decide) hd
  have hpos : 0 < Nat.gcd f 3 := Nat.gcd_pos_of_pos_right f (by decide)
  by_cases h1 : Nat.gcd f 3 = 1
  · exact h1
  · have hne2 : Nat.gcd f 3 ≠ 2 := by
      intro h2
      have : 2 ∣ 3 := by
        simp [h2] at hd
      rw [Nat.dvd_iff_mod_eq_zero] at this
      omega
    have h3 : Nat.gcd f 3 = 3 := by omega
    have hdiv : 3 ∣ f := by
      simpa [h3] using hf'
    rw [Nat.dvd_iff_mod_eq_zero] at hdiv
    omega

theorem displayed_new_factors :
    newHorizonFactor 0 = 7 ∧ newHorizonFactor 1 = 1387 ∧
    newHorizonFactor 2 = 22906579627 := by decide

theorem cube_identity (z : Nat) (hz : 1 ≤ z) :
    (z - 1) * (z * z + z + 1) + 1 = z * z * z := by
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le hz
  simp [Nat.mul_add, Nat.mul_comm]
  ac_rfl

theorem horizon_base_succ (h : Nat) : horizonBase (h + 1) = horizonBase h * horizonBase h * horizonBase h := by
  unfold horizonBase
  have hexp : 3 ^ (h + 1) = 3 ^ h * 3 := by rw [Nat.pow_succ]
  rw [hexp, Nat.pow_mul]
  rw [show 3 = 2 + 1 by decide, Nat.pow_succ, Nat.pow_two]

theorem horizon_product_closed_form (h : Nat) :
    horizonProduct h * 3 ^ (h + 1) + 1 = 4 ^ (3 ^ h) := by
  induction h with
  | zero => decide
  | succ h ih =>
    have hf := new_horizon_factor_mul h
    have hz : 1 ≤ horizonBase h := Nat.succ_le_of_lt (Nat.pow_pos (by decide))
    have hcube := cube_identity (horizonBase h) hz
    have hbase : horizonBase h = 4 ^ (3 ^ h) := rfl
    have hnext := horizon_base_succ h
    -- K_{h+1} * 3^{h+2} + 1 = z^3
    calc
      horizonProduct (h + 1) * 3 ^ (h + 2) + 1
          = horizonProduct h * newHorizonFactor h * (3 ^ (h + 1) * 3) + 1 := by
            simp [horizonProduct, Nat.pow_succ]
      _ = horizonProduct h * 3 ^ (h + 1) * (3 * newHorizonFactor h) + 1 := by
            ac_rfl
      _ = horizonProduct h * 3 ^ (h + 1) * (horizonBase h * horizonBase h + horizonBase h + 1) + 1 := by
            rw [hf]
      _ = (horizonBase h - 1) * (horizonBase h * horizonBase h + horizonBase h + 1) + 1 := by
            have : horizonProduct h * 3 ^ (h + 1) = horizonBase h - 1 := by
              rw [hbase] at *
              omega
            rw [this]
      _ = horizonBase h * horizonBase h * horizonBase h := hcube
      _ = horizonBase (h + 1) := hnext.symm
      _ = 4 ^ (3 ^ (h + 1)) := rfl

theorem divisor_of_horizon_product_divides_base_sub_one (h g : Nat)
    (hg : g ∣ horizonProduct h) : g ∣ horizonBase h - 1 := by
  have hclosed := horizon_product_closed_form h
  have hbase : horizonBase h = 4 ^ (3 ^ h) := rfl
  have : horizonProduct h * 3 ^ (h + 1) = horizonBase h - 1 := by
    rw [hbase]
    omega
  rw [← this]
  exact Nat.dvd_mul_right_of_dvd hg _


theorem factor_dvd_later_product (i j : Nat) (hij : i < j) :
    newHorizonFactor i ∣ horizonProduct j := by
  induction j with
  | zero => omega
  | succ j ih =>
    simp [horizonProduct]
    by_cases h : i = j
    · subst h
      exact Nat.dvd_mul_left _ _
    · have : i < j := by omega
      exact Nat.dvd_mul_right_of_dvd (ih this) _

theorem mod_eq_one_of_dvd_sub_one (g a : Nat) (ha : 1 ≤ a) (h : g ∣ a - 1) :
    a % g = 1 % g := by
  rcases h with ⟨k, hk⟩
  have : a = g * k + 1 := by omega
  rw [this, Nat.add_mod, Nat.mul_mod]
  simp

theorem dvd_sub_one_of_mod_eq (g a : Nat) (ha : 1 ≤ a) (h : a % g = 1 % g) :
    g ∣ a - 1 := by
  by_cases hg : g ≤ 1
  · have : g = 0 ∨ g = 1 := by omega
    cases this with
    | inl h0 =>
      subst h0
      simp at h
      have : a = 1 := by simpa using h
      simp [this]
    | inr h1 =>
      subst h1
      exact Nat.one_dvd _
  · have hg2 : 2 ≤ g := by omega
    have h1 : 1 % g = 1 := Nat.mod_eq_of_lt (by omega)
    have haeq : a % g = 1 := by omega
    refine ⟨a / g, ?_⟩
    have hsplit : a = g * (a / g) + a % g := (Nat.div_add_mod a g).symm
    omega

theorem base_mod_of_dvd_product (h g : Nat) (hg : g ∣ horizonProduct h) :
    horizonBase h % g = 1 % g := by
  apply mod_eq_one_of_dvd_sub_one
  · exact Nat.succ_le_of_lt (Nat.pow_pos (by decide))
  · exact divisor_of_horizon_product_divides_base_sub_one h g hg

theorem cube_sum_add (g z : Nat) (hz : 1 ≤ z) (h : g ∣ z - 1) :
    ∃ t, z * z + z + 1 = 3 + g * t := by
  rcases h with ⟨k, hk⟩
  refine ⟨k * (z + 2), ?_⟩
  have hz' : z = (z - 1) + 1 := by omega
  have hmul : (z - 1) * (z + 2) = g * (k * (z + 2)) := by
    rw [hk, Nat.mul_assoc]
  have hexp : (z - 1) * (z + 2) + 3 = z * z + z + 1 := by
    obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le hz
    simp [Nat.mul_add, Nat.mul_comm]
    omega
  omega



theorem gcd_dvd_one_of_factor (g f : Nat) (hf : f % 3 = 1)
    (hgf : g ∣ f) (hsum : ∃ t, 3 * f = 3 + g * t) : g ∣ 1 := by
  have hcop : Nat.gcd f 3 = 1 := coprime_three_of_mod_one f hf
  have hg3 : Nat.gcd g 3 = 1 := by
    have hgf3 : Nat.gcd g 3 ∣ f := Nat.dvd_trans (Nat.gcd_dvd_left g 3) hgf
    have h3 : Nat.gcd g 3 ∣ 3 := Nat.gcd_dvd_right g 3
    have : Nat.gcd g 3 ∣ Nat.gcd f 3 := Nat.dvd_gcd hgf3 h3
    simpa [hcop] using this
  rcases hsum with ⟨t, ht⟩
  have hfpos : 1 ≤ f := by
    by_cases hf0 : f = 0
    · subst hf0; simp at hf
    · omega
  have hdiff : g * t = 3 * (f - 1) := by
    have : 3 * f = 3 * (f - 1) + 3 := by omega
    omega
  have hgdvd : g ∣ 3 * (f - 1) := ⟨t, hdiff.symm⟩
  have hcopg : Nat.Coprime g 3 := hg3
  have hgfm : g ∣ f - 1 := Nat.Coprime.dvd_of_dvd_mul_left hcopg hgdvd
  have : g ∣ f - (f - 1) := Nat.dvd_sub hgf hgfm
  have hone : f - (f - 1) = 1 := by omega
  simpa [hone] using this

theorem new_factor_dvd_product_pred (i : Nat) :
    newHorizonFactor i ∣ horizonProduct (i + 1) := by
  simp [horizonProduct]
  exact Nat.dvd_mul_left _ _

theorem pairwise_coprime_new_factors (i j : Nat) (hij : i < j) :
    Nat.gcd (newHorizonFactor i) (newHorizonFactor j) = 1 := by
  let g := Nat.gcd (newHorizonFactor i) (newHorizonFactor j)
  have hgi : g ∣ newHorizonFactor i := Nat.gcd_dvd_left _ _
  have hgj : g ∣ newHorizonFactor j := Nat.gcd_dvd_right _ _
  have hprod : g ∣ horizonProduct j := Nat.dvd_trans hgi (factor_dvd_later_product i j hij)
  have hbase : g ∣ horizonBase j - 1 :=
    divisor_of_horizon_product_divides_base_sub_one j g hprod
  have hz : 1 ≤ horizonBase j := Nat.succ_le_of_lt (Nat.pow_pos (by decide))
  rcases cube_sum_add g (horizonBase j) hz hbase with ⟨t, ht⟩
  have hmul := new_horizon_factor_mul j
  have hsum : ∃ t, 3 * newHorizonFactor j = 3 + g * t := ⟨t, by omega⟩
  have hg1 : g ∣ 1 := gcd_dvd_one_of_factor g (newHorizonFactor j)
    (new_horizon_factor_mod_three j) hgj hsum
  exact Nat.dvd_one.mp hg1


/-! ## One integer tests every closing sister -/

/--
The fixed route gives `3^(n-1) * p + L = 2^S * s`.
Closure of the missing step gives `3 * s + 1 = 2^e * parent`.
Then the route integer `2^S + 3*L` equals `parent * (2^(S+e) - 3^n)`.
-/
theorem closing_sister_route_integer
    (n S L s parent missing : Nat)
    (hn : 1 ≤ n)
    (hroute : 3 ^ (n - 1) * parent + L = 2 ^ S * s)
    (hclose : 3 * s + 1 = 2 ^ missing * parent)
    (hpow : 3 ^ n ≤ 2 ^ (S + missing)) :
    2 ^ S + 3 * L = parent * (2 ^ (S + missing) - 3 ^ n) := by
  have hn' : n = (n - 1) + 1 := by omega
  have h3n : 3 ^ n = 3 * 3 ^ (n - 1) := by
    conv => lhs; rw [hn']
    rw [Nat.pow_succ, Nat.mul_comm]
  have hmul : 3 * (3 ^ (n - 1) * parent + L) = 3 * (2 ^ S * s) := by rw [hroute]
  have hleft : 3 * (3 ^ (n - 1) * parent + L) = 3 ^ n * parent + 3 * L := by
    rw [Nat.mul_add, h3n, Nat.mul_assoc]
  have hright : 3 * (2 ^ S * s) = 2 ^ S * (3 * s) := by
    ac_rfl
  have hs : 3 * s = 2 ^ missing * parent - 1 := by omega
  have hparentpos : 1 ≤ 2 ^ missing * parent := by omega
  rw [hleft, hright, hs] at hmul
  have hdist : 2 ^ S * (2 ^ missing * parent - 1) = 2 ^ S * (2 ^ missing * parent) - 2 ^ S := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [hdist] at hmul
  have hpowadd : 2 ^ (S + missing) * parent = 2 ^ S * (2 ^ missing * parent) := by
    rw [Nat.pow_add, Nat.mul_assoc]
  have hle : 2 ^ S ≤ 2 ^ S * (2 ^ missing * parent) := Nat.le_mul_of_pos_right _ hparentpos
  have hle2 : 3 ^ n * parent ≤ 2 ^ (S + missing) * parent := Nat.mul_le_mul_right _ hpow
  rw [← hpowadd] at hmul hle
  have hsub : parent * (2 ^ (S + missing) - 3 ^ n) =
      2 ^ (S + missing) * parent - 3 ^ n * parent := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_comm parent, Nat.mul_comm parent]
  omega


theorem closing_sister_divisor
    (n S L s parent missing B d : Nat)
    (hn : 1 ≤ n)
    (hroute : 3 ^ (n - 1) * parent + L = 2 ^ S * s)
    (hclose : 3 * s + 1 = 2 ^ missing * parent)
    (hpow : 3 ^ n ≤ 2 ^ (S + missing))
    (hB : B = 2 ^ S + 3 * L)
    (hd : d * parent = B) :
    d + 3 ^ n = 2 ^ (S + missing) := by
  have h := closing_sister_route_integer n S L s parent missing hn hroute hclose hpow
  have hmul : d * parent = parent * (2 ^ (S + missing) - 3 ^ n) := by
    rw [hd, hB, h]
  by_cases hp : parent = 0
  · subst hp
    simp at hclose
  · have hppos : 0 < parent := Nat.pos_of_ne_zero hp
    have : d = 2 ^ (S + missing) - 3 ^ n := by
      apply Nat.eq_of_mul_eq_mul_right hppos
      simpa [Nat.mul_comm] using hmul
    omega


theorem parent_dvd_route_integer
    (n S L s parent missing B : Nat)
    (hn : 1 ≤ n)
    (hroute : 3 ^ (n - 1) * parent + L = 2 ^ S * s)
    (hclose : 3 * s + 1 = 2 ^ missing * parent)
    (hpow : 3 ^ n ≤ 2 ^ (S + missing))
    (hB : B = 2 ^ S + 3 * L) :
    parent ∣ B := by
  have h := closing_sister_route_integer n S L s parent missing hn hroute hclose hpow
  exact ⟨2 ^ (S + missing) - 3 ^ n, by rw [hB, h]⟩

theorem no_closing_sister_of_no_divisor
    (n S B : Nat)
    (hnone : ∀ d, d ∣ B → ¬ (2 ^ (S + 1) ∣ d + 3 ^ n)) :
    ∀ s parent missing L,
      1 ≤ n →
      1 ≤ missing →
      0 < parent →
      3 ^ (n - 1) * parent + L = 2 ^ S * s →
      3 * s + 1 = 2 ^ missing * parent →
      3 ^ n ≤ 2 ^ (S + missing) →
      B = 2 ^ S + 3 * L →
      False := by
  intro s parent missing L hn hmiss hp hroute hclose hpow hB
  have hpdvd : parent ∣ B :=
    parent_dvd_route_integer n S L s parent missing B hn hroute hclose hpow hB
  have hdvd : (B / parent) ∣ B := ⟨parent, (Nat.div_mul_cancel hpdvd).symm⟩
  have heq : (B / parent) + 3 ^ n = 2 ^ (S + missing) :=
    closing_sister_divisor n S L s parent missing B (B / parent) hn hroute hclose hpow hB
      (Nat.div_mul_cancel hpdvd)
  have htwos : 2 ^ (S + 1) ∣ (B / parent) + 3 ^ n := by
    rw [heq]
    exact Nat.pow_dvd_pow 2 (by omega)
  exact hnone (B / parent) hdvd htwos


theorem route_integer_mod_three (S L : Nat) : (2 ^ S + 3 * L) % 3 = 2 ^ S % 3 := by
  rw [Nat.add_mod]
  simp

theorem two_pow_coprime_three (S : Nat) : Nat.gcd (2 ^ S) 3 = 1 := by
  have h : 2 ^ S % 3 = 1 ∨ 2 ^ S % 3 = 2 := by
    induction S with
    | zero => decide
    | succ S ih =>
      rw [Nat.pow_succ, Nat.mul_mod]
      cases ih with
      | inl h => rw [h]; decide
      | inr h => rw [h]; decide
  cases h with
  | inl h =>
    exact coprime_three_of_mod_one _ h
  | inr h =>
    have hd : Nat.gcd (2 ^ S) 3 ∣ 3 := Nat.gcd_dvd_right _ _
    have hf : Nat.gcd (2 ^ S) 3 ∣ 2 ^ S := Nat.gcd_dvd_left _ _
    have hle : Nat.gcd (2 ^ S) 3 ≤ 3 := Nat.le_of_dvd (by decide) hd
    have hpos : 0 < Nat.gcd (2 ^ S) 3 := Nat.gcd_pos_of_pos_right _ (by decide)
    by_cases h1 : Nat.gcd (2 ^ S) 3 = 1
    · exact h1
    · have hne2 : Nat.gcd (2 ^ S) 3 ≠ 2 := by
        intro h2
        have : 2 ∣ 3 := by simp [h2] at hd
        rw [Nat.dvd_iff_mod_eq_zero] at this
        omega
      have h3 : Nat.gcd (2 ^ S) 3 = 3 := by omega
      have : 3 ∣ 2 ^ S := by simpa [h3] using hf
      rw [Nat.dvd_iff_mod_eq_zero] at this
      omega


/-! ## Shared factor of consecutive branching parents -/

theorem shared_factor_equation
    (S e n u parent B : Nat)
    (heq : 2 ^ (S + e) * u = B + 3 ^ n * parent) :
    2 ^ (S + e) * u = B + 3 ^ n * parent := heq

theorem gcd_parents_eq_gcd_route
    (S e n u parent B : Nat)
    (hu3 : Nat.gcd u 3 = 1)
    (heq : 2 ^ (S + e) * u = B + 3 ^ n * parent) :
    Nat.gcd u parent = Nat.gcd u B := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd
    · exact Nat.gcd_dvd_left _ _
    · -- gcd(u,parent) divides B = 2^(S+e)*u - 3^n*parent
      have hg_u : Nat.gcd u parent ∣ u := Nat.gcd_dvd_left _ _
      have hg_p : Nat.gcd u parent ∣ parent := Nat.gcd_dvd_right _ _
      have hleft : Nat.gcd u parent ∣ 2 ^ (S + e) * u := Nat.dvd_mul_left_of_dvd hg_u _
      have hright : Nat.gcd u parent ∣ 3 ^ n * parent := Nat.dvd_mul_left_of_dvd hg_p _
      have hB : B = 2 ^ (S + e) * u - 3 ^ n * parent := by omega
      rw [hB]
      exact Nat.dvd_sub hleft hright
  · apply Nat.dvd_gcd
    · exact Nat.gcd_dvd_left _ _
    · -- gcd(u,B) divides 3^n * parent, and is coprime to 3, so divides parent
      have hg_u : Nat.gcd u B ∣ u := Nat.gcd_dvd_left _ _
      have hg_B : Nat.gcd u B ∣ B := Nat.gcd_dvd_right _ _
      have hleft : Nat.gcd u B ∣ 2 ^ (S + e) * u := Nat.dvd_mul_left_of_dvd hg_u _
      have hp : 3 ^ n * parent = 2 ^ (S + e) * u - B := by omega
      have hdiv : Nat.gcd u B ∣ 3 ^ n * parent := by
        rw [hp]
        exact Nat.dvd_sub hleft hg_B
      have hg3 : Nat.gcd (Nat.gcd u B) 3 = 1 := by
        have h1 : Nat.gcd (Nat.gcd u B) 3 ∣ u :=
          Nat.dvd_trans (Nat.gcd_dvd_left _ _) hg_u
        have h2 : Nat.gcd (Nat.gcd u B) 3 ∣ 3 := Nat.gcd_dvd_right _ _
        have : Nat.gcd (Nat.gcd u B) 3 ∣ Nat.gcd u 3 := Nat.dvd_gcd h1 h2
        simpa [hu3] using this
      have hcop : Nat.Coprime (Nat.gcd u B) (3 ^ n) := by
        exact Nat.Coprime.pow_right n hg3
      exact Nat.Coprime.dvd_of_dvd_mul_left hcop hdiv


theorem odd_coprime_two (m : Nat) (h : m % 2 = 1) : Nat.gcd m 2 = 1 := by
  have hd : Nat.gcd m 2 ∣ 2 := Nat.gcd_dvd_right m 2
  have hm : Nat.gcd m 2 ∣ m := Nat.gcd_dvd_left m 2
  have hle : Nat.gcd m 2 ≤ 2 := Nat.le_of_dvd (by decide) hd
  have hpos : 0 < Nat.gcd m 2 := Nat.gcd_pos_of_pos_right m (by decide)
  by_cases h1 : Nat.gcd m 2 = 1
  · exact h1
  · have h2 : Nat.gcd m 2 = 2 := by omega
    have : 2 ∣ m := by simpa [h2] using hm
    rw [Nat.dvd_iff_mod_eq_zero] at this
    omega

theorem gcd_proposed_eq_gcd_route
    (S e n u parent B : Nat)
    (hpodd : parent % 2 = 1)
    (heq : 2 ^ (S + e) * u = B + 3 ^ n * parent) :
    Nat.gcd parent u = Nat.gcd parent B := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd
    · exact Nat.gcd_dvd_left _ _
    · have hg_p : Nat.gcd parent u ∣ parent := Nat.gcd_dvd_left _ _
      have hg_u : Nat.gcd parent u ∣ u := Nat.gcd_dvd_right _ _
      have hleft : Nat.gcd parent u ∣ 2 ^ (S + e) * u := Nat.dvd_mul_left_of_dvd hg_u _
      have hright : Nat.gcd parent u ∣ 3 ^ n * parent := Nat.dvd_mul_left_of_dvd hg_p _
      have hB : B = 2 ^ (S + e) * u - 3 ^ n * parent := by omega
      rw [hB]
      exact Nat.dvd_sub hleft hright
  · apply Nat.dvd_gcd
    · exact Nat.gcd_dvd_left _ _
    · have hg_p : Nat.gcd parent B ∣ parent := Nat.gcd_dvd_left _ _
      have hg_B : Nat.gcd parent B ∣ B := Nat.gcd_dvd_right _ _
      have hright : Nat.gcd parent B ∣ 3 ^ n * parent := Nat.dvd_mul_left_of_dvd hg_p _
      have hdiv : Nat.gcd parent B ∣ 2 ^ (S + e) * u := by
        rw [heq]
        exact Nat.dvd_add hg_B hright
      have hodd : parent % 2 = 1 := hpodd
      have hgodd : Nat.gcd parent B % 2 = 1 := by
        have hdvd : Nat.gcd parent B ∣ parent := hg_p
        rcases hdvd with ⟨k, hk⟩
        have hmul : (Nat.gcd parent B * k) % 2 = 1 := by
          rw [← hk]
          exact hodd
        rw [Nat.mul_mod] at hmul
        by_cases he : Nat.gcd parent B % 2 = 0
        · rw [he] at hmul
          omega
        · omega
      have hg2 : Nat.gcd (Nat.gcd parent B) 2 = 1 := odd_coprime_two _ hgodd
      have hcop : Nat.Coprime (Nat.gcd parent B) (2 ^ (S + e)) :=
        Nat.Coprime.pow_right _ hg2
      exact Nat.Coprime.dvd_of_dvd_mul_left hcop hdiv

theorem common_factor_persists
    (S e n u parent B nextParent : Nat)
    (hu3 : Nat.gcd u 3 = 1)
    (hp3 : Nat.gcd parent 3 = 1)
    (hnextOdd : parent % 2 = 1)
    (heq : 2 ^ (S + e) * u = B + 3 ^ n * parent)
    (hnext : 2 ^ (S + e) * parent = B + 3 ^ n * nextParent) :
    Nat.gcd parent nextParent = Nat.gcd u parent := by
  have h1 := gcd_parents_eq_gcd_route S e n u parent B hu3 heq
  have h2 := gcd_parents_eq_gcd_route S e n parent nextParent B hp3 hnext
  have h3 := gcd_proposed_eq_gcd_route S e n u parent B hnextOdd heq
  -- h1 : gcd u parent = gcd u B
  -- h3 : gcd parent u = gcd parent B
  -- h2 : gcd parent nextParent = gcd parent B
  calc
    Nat.gcd parent nextParent = Nat.gcd parent B := h2
    _ = Nat.gcd parent u := h3.symm
    _ = Nat.gcd u parent := Nat.gcd_comm _ _


/-! ## Collar-stand chains -/

def collarActual (j : Nat) : Nat := 209 + 729 * j
def collarProposed (j : Nat) : Nat := 371 + 1296 * j

theorem collar_parent_relation (j : Nat) :
    16 * collarActual j = 9 * collarProposed j + 5 := by
  unfold collarActual collarProposed
  omega

theorem collar_gcd_divides_five (j : Nat) :
    Nat.gcd (collarActual j) (collarProposed j) ∣ 5 := by
  have hrel := collar_parent_relation j
  have hg_u : Nat.gcd (collarActual j) (collarProposed j) ∣ collarActual j := Nat.gcd_dvd_left _ _
  have hg_p : Nat.gcd (collarActual j) (collarProposed j) ∣ collarProposed j := Nat.gcd_dvd_right _ _
  have hleft : Nat.gcd (collarActual j) (collarProposed j) ∣ 16 * collarActual j :=
    Nat.dvd_mul_left_of_dvd hg_u _
  have hright : Nat.gcd (collarActual j) (collarProposed j) ∣ 9 * collarProposed j :=
    Nat.dvd_mul_left_of_dvd hg_p _
  have : 5 = 16 * collarActual j - 9 * collarProposed j := by omega
  rw [this]
  exact Nat.dvd_sub hleft hright

theorem collar_gcd_one_or_five (j : Nat) :
    Nat.gcd (collarActual j) (collarProposed j) = 1 ∨
    Nat.gcd (collarActual j) (collarProposed j) = 5 := by
  have hd := collar_gcd_divides_five j
  have hle : Nat.gcd (collarActual j) (collarProposed j) ≤ 5 := Nat.le_of_dvd (by decide) hd
  have hpos : 0 < Nat.gcd (collarActual j) (collarProposed j) :=
    Nat.gcd_pos_of_pos_right _ (by unfold collarProposed; omega)
  rcases hd with ⟨k, hk⟩
  have hk' : Nat.gcd (collarActual j) (collarProposed j) * k = 5 := hk.symm
  have : Nat.gcd (collarActual j) (collarProposed j) = 1 ∨
      Nat.gcd (collarActual j) (collarProposed j) = 5 := by
    by_cases h1 : Nat.gcd (collarActual j) (collarProposed j) = 1
    · exact Or.inl h1
    · right
      -- 5 is prime, divisor is 1 or 5
      have hne : ∀ d, d ∣ 5 → d = 1 ∨ d = 5 := by
        intro d hd5
        have hle5 : d ≤ 5 := Nat.le_of_dvd (by decide) hd5
        have hpos5 : 0 < d := by
          cases d with
          | zero =>
            rcases hd5 with ⟨k, hk⟩
            omega
          | succ d => omega
        match d with
        | 1 => exact Or.inl rfl
        | 2 =>
          rw [Nat.dvd_iff_mod_eq_zero] at hd5
          omega
        | 3 =>
          rw [Nat.dvd_iff_mod_eq_zero] at hd5
          omega
        | 4 =>
          rw [Nat.dvd_iff_mod_eq_zero] at hd5
          omega
        | 5 => exact Or.inr rfl
        | d+6 => omega
      cases hne _ (collar_gcd_divides_five j) with
      | inl h => exact False.elim (h1 h)
      | inr h => exact h
  exact this

theorem collar_step_preserves_scaled_index (j next : Nat)
    (h : 9 * next = 16 * j + 2) :
    9 * (7 * next + 2) = 16 * (7 * j + 2) := by
  omega

theorem collar_chain_length
    (j next k : Nat)
    (hstep : 9 * next = 16 * j + 2)
    (hdiv : 9 ^ (k + 1) ∣ 7 * j + 2) :
    9 ^ k ∣ 7 * next + 2 := by
  have hrel := collar_step_preserves_scaled_index j next hstep
  rcases hdiv with ⟨t, ht⟩
  refine ⟨16 * t, ?_⟩
  have : 9 * (7 * next + 2) = 9 * (9 ^ k * (16 * t)) := by
    rw [hrel, ht, Nat.pow_succ]
    ac_rfl
  exact Nat.eq_of_mul_eq_mul_left (by decide) this


theorem collar_actual_mod_five (j : Nat) : collarActual j % 5 = (4 + 4 * j) % 5 := by
  unfold collarActual
  omega

theorem five_dvd_collar_actual_iff (j : Nat) : 5 ∣ collarActual j ↔ j % 5 = 4 := by
  rw [Nat.dvd_iff_mod_eq_zero, collar_actual_mod_five]
  omega

theorem collar_gcd_eq_five_of_mod (j : Nat) (hj : j % 5 = 4) :
    Nat.gcd (collarActual j) (collarProposed j) = 5 := by
  have h5u : 5 ∣ collarActual j := (five_dvd_collar_actual_iff j).2 hj
  have hrel := collar_parent_relation j
  have h5p : 5 ∣ collarProposed j := by
    -- 9 p = 16 u - 5, and 5 divides 16u and 5
    have h9 : 9 * collarProposed j = 16 * collarActual j - 5 := by omega
    have hleft : 5 ∣ 9 * collarProposed j := by
      rw [h9]
      exact Nat.dvd_sub (Nat.dvd_mul_left_of_dvd h5u _) (Nat.dvd_refl 5)
    have hcop : Nat.Coprime 5 9 := by decide
    exact Nat.Coprime.dvd_of_dvd_mul_left hcop hleft
  have hgcd : 5 ∣ Nat.gcd (collarActual j) (collarProposed j) := Nat.dvd_gcd h5u h5p
  have hcases := collar_gcd_one_or_five j
  cases hcases with
  | inl h =>
    rw [h] at hgcd
    have : 5 ≤ 1 := Nat.le_of_dvd (by decide) hgcd
    omega
  | inr h => exact h

theorem collar_gcd_eq_one_of_mod (j : Nat) (hj : j % 5 ≠ 4) :
    Nat.gcd (collarActual j) (collarProposed j) = 1 := by
  have hcases := collar_gcd_one_or_five j
  cases hcases with
  | inl h => exact h
  | inr h =>
    have h5 : 5 ∣ collarActual j := by
      have := Nat.gcd_dvd_left (collarActual j) (collarProposed j)
      simpa [h] using this
    have : j % 5 = 4 := (five_dvd_collar_actual_iff j).1 h5
    exact False.elim (hj this)


theorem collar_step_preserves_five_residue (j next : Nat)
    (h : 9 * next = 16 * j + 2) :
    (j % 5 = 4) ↔ (next % 5 = 4) := by
  have hmod : (9 * next) % 5 = (16 * j + 2) % 5 := by rw [h]
  omega

theorem collar_step_preserves_gcd (j next : Nat)
    (h : 9 * next = 16 * j + 2) :
    Nat.gcd (collarActual next) (collarProposed next) =
      Nat.gcd (collarActual j) (collarProposed j) := by
  have hres := collar_step_preserves_five_residue j next h
  by_cases hj : j % 5 = 4
  · have hn : next % 5 = 4 := hres.1 hj
    rw [collar_gcd_eq_five_of_mod j hj, collar_gcd_eq_five_of_mod next hn]
  · have hn : next % 5 ≠ 4 := by
      intro hn
      exact hj (hres.2 hn)
    rw [collar_gcd_eq_one_of_mod j hj, collar_gcd_eq_one_of_mod next hn]


/-! ## Repeated rows -/

def rowLossAux : Nat → Nat → List Nat → Nat
  | _, L, [] => L
  | i, L, e :: rest => rowLossAux (i + 1) (2 ^ e * L + 3 ^ i) rest

def rowLoss (row : List Nat) : Nat := rowLossAux 0 0 row

theorem row_loss_examples :
    rowLoss [2, 2, 1] = 23 ∧ rowLoss [1, 1, 3] = 49 ∧
    rowLoss [1, 3, 1] = 31 ∧ rowLoss [3, 1, 1] = 19 := by decide

theorem hundred_row_equality : 11 * 72 = 8 * (100 - 1) := by decide

theorem ratio_three_halves : 3 ^ 8 < 2 ^ 8 * 3 ^ 3 := by decide

theorem repeated_row_divisor : (32 ^ 3 - 27 ^ 3) / (32 - 27) = 2617 := by decide


theorem three_pow_odd (i : Nat) : 3 ^ i % 2 = 1 := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]

theorem row_loss_step_odd (e L i : Nat) (he : 1 ≤ e) :
    (2 ^ e * L + 3 ^ i) % 2 = 1 := by
  have hpow : 2 ^ e % 2 = 0 := by
    cases e with
    | zero => omega
    | succ e =>
      rw [Nat.pow_succ, Nat.mul_mod]
      simp
  rw [Nat.add_mod, Nat.mul_mod, hpow, three_pow_odd]
  simp

end SisterLineageProofs
end LeanStructural
