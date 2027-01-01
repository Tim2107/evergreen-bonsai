/-!
# TwoExceptionWindows

Exact arithmetic for the two-exception window test, the collar and neck
shape matches, and the spacing of sinus indices read through GR and GGR passages.

The general cancellation argument and the row test are not reproved in full.
The identities below are the numerical and algebraic pieces that can be checked
in pure natural numbers.
-/

namespace LeanStructural
namespace TwoExceptions

/-! ## The collar example -/ 

/-- Grouped costs of R R G G R G G R G G R R R followed by planting. -/
def collarCosts : List Nat := [1, 1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 1, 3]

theorem collar_shoot_count : collarCosts.length = 13 := by decide

theorem collar_doubling_count : collarCosts.sum = 21 := by decide

theorem collar_two_low_windows :
    (1 + 1 + 2 = 4) ∧ (1 + 3 + 1 = 5) ∧ (3 + 1 + 1 = 5) := by decide

theorem collar_modulus : 2 ^ 21 - 3 ^ 13 = 502829 := by decide

theorem collar_modulus_residue : 502829 % 8 = 5 := by decide

theorem collar_seed_step : 2 * 271687462187813 = 3 * 181124974791875 + 1 := by decide

theorem collar_bearer : 89343549691951 % 3 = 1 := by decide

theorem collar_planting : 4 * 89343549691951 + 1 = 357374198767805 := by decide

theorem collar_unused_green : 4 * 89343549691951 = 3 * 119124732922601 + 1 := by decide

theorem collar_unused_red : 2 * 119124732922601 = 3 * 79416488615067 + 1 := by decide

theorem collar_vine : 79416488615067 % 3 = 0 := by decide

/-! ## The neck example -/ 

def neckCosts : List Nat := [1, 2, 1, 2, 1, 2, 2, 2, 1, 2, 1, 2, 1, 3]

theorem neck_shoot_count : neckCosts.length = 14 := by decide

theorem neck_doubling_count : neckCosts.sum = 23 := by decide

theorem neck_planting : 4 * 301038852993703 + 1 = 1204155411974813 := by decide

theorem neck_unused_green : 4 * 301038852993703 = 3 * 401385137324937 + 1 := by decide

theorem neck_vine : 401385137324937 % 3 = 0 := by decide

theorem neck_seed_step : 2 * 686578512985445 = 3 * 457719008656963 + 1 := by decide

/-! ## Window sums written out -/ 

def windowSum (costs : List Nat) (start width : Nat) : Nat :=
  let n := costs.length
  (List.range width).foldl (fun acc j => acc + costs.getD ((start + j) % n) 0) 0

theorem collar_windows_width_three :
    (List.range 13).map (fun i => windowSum collarCosts i 3) =
      [4, 5, 5, 5, 5, 5, 5, 5, 5, 4, 5, 5, 5] := by decide

theorem neck_windows_width_six :
    (List.range 14).map (fun i => windowSum neckCosts i 6) =
      [9, 10, 10, 10, 10, 10, 10, 9, 10, 10, 10, 10, 10, 10] := by decide

theorem collar_exceptions_are_low :
    windowSum collarCosts 0 3 = 4 ∧ windowSum collarCosts 9 3 = 4 ∧
    windowSum collarCosts 1 3 = 5 := by decide

theorem neck_exceptions_are_low :
    windowSum neckCosts 0 6 = 9 ∧ windowSum neckCosts 7 6 = 9 ∧
    windowSum neckCosts 1 6 = 10 := by decide

/-! ## Large family parameters -/ 

theorem large_collar_parameters :
    4 * 136382021581090889989578070191 > 466293211660425323025533698595 ∧
    466293211660425323025533698595 > 3 * 136382021581090889989578070191 ∧
    466293211660425323025533698595 % 2 = 1 ∧
    (136382021581090889989578070191 * 290018006858822128380673693491) %
      466293211660425323025533698595 = 1 ∧
    466293211660425323025533698595 + 2 * 136382021581090889989578070191 =
      739057254822607103004689838977 := by decide

theorem large_neck_parameters :
    2 * 46517316792131581 = 93034633584263162 ∧
    3 * 46517316792131581 + 7904455122995460 = 147456405499390203 ∧
    (7904455122995460 * 6234549927241963) % 46517316792131581 = 1 ∧
    2 * 6234549927241963 = 12469099854483926 := by decide

/-! ## Spacing of sinus indices -/ 

theorem spacing_table :
    11 < 205 ∧ 205 = 205 ∧ 205 < 13997 := by decide

theorem spacing_witness_gap : 758687213 - 758673216 = 13997 := by decide

theorem unbounded_column_bounds :
    4 * 9 ^ 69 ≤ 13997 * 8 ^ 69 ∧ 4 * 32 ^ 48 ≤ 13997 * 27 ^ 48 := by decide

/-! ## Grouped planting identity

Planting after a grouped output multiplies the relation by four:
3 * (4 * z + 1) + 1 = 4 * (3 * z + 1). -/

theorem planting_grouping (z : Nat) : 3 * (4 * z + 1) + 1 = 4 * (3 * z + 1) := by
  omega

/-- A red shoot followed by planting sends x to (8x − 1) / 3, written without division. -/
theorem red_then_planting (x y z : Nat)
    (hred : 3 * y + 1 = 2 * x)
    (hplant : z = 4 * y + 1) :
    3 * z + 1 = 8 * x := by
  omega

/-- A green shoot followed by planting sends x to (16x − 1) / 3. -/
theorem green_then_planting (x y z : Nat)
    (hgreen : 3 * y + 1 = 4 * x)
    (hplant : z = 4 * y + 1) :
    3 * z + 1 = 16 * x := by
  omega

/-! ## Residue of the denominator -/ 

theorem three_odd_power_mod_eight (k : Nat) : 3 ^ (2 * k + 1) % 8 = 3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [h, Nat.pow_add, Nat.mul_mod, ih]

theorem two_power_mod_eight (a : Nat) (ha : 3 ≤ a) : 2 ^ a % 8 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [Nat.pow_add]
  simp

/-- For an odd shoot count of at least three, and enough doublings that the denominator is positive,
the denominator is 5 modulo 8 when the doubling count is at least 3. -/
theorem denominator_odd_shoots (k a : Nat) (ha : 3 ≤ a) (hpos : 3 ^ (2 * k + 1) < 2 ^ a) :
    (2 ^ a - 3 ^ (2 * k + 1)) % 8 = 5 := by
  have h2 := two_power_mod_eight a ha
  have h3 := three_odd_power_mod_eight k
  have hle : 3 ^ (2 * k + 1) ≤ 2 ^ a := Nat.le_of_lt hpos
  omega

/-! ## Sign counts on small moduli -/ 

def turnedAround (modulus factor : Nat) : Nat :=
  (List.range (modulus / 2)).foldl
    (fun acc j => if modulus / 2 < (factor * (j + 1)) % modulus then acc + 1 else acc) 0

theorem sign_modulus_five :
    turnedAround 5 2 = 1 ∧ turnedAround 5 4 = 2 := by decide

theorem sign_modulus_thirteen :
    turnedAround 13 2 = 3 ∧ turnedAround 13 12 = 6 := by decide

theorem sign_modulus_twenty_three :
    turnedAround 23 2 = 6 ∧ turnedAround 23 3 = 4 ∧ turnedAround 23 22 = 11 := by decide

/-! ## Conditional form of the two-exception conclusion

If the two exceptional weights add to zero modulo the denominator, and their ratio
cannot be −1, the configuration is impossible. The missing pages contain the
argument that the ratio has the opposite permutation sign. That step is a hypothesis. -/

theorem impossible_of_opposite_sign
    (ratioIsNegativeOne ratioHasOppositeSign : Prop)
    (cancel : ratioIsNegativeOne)
    (opposite : ratioIsNegativeOne → ratioHasOppositeSign)
    (clash : ratioHasOppositeSign → False) : False :=
  clash (opposite cancel)

end TwoExceptions
end LeanStructural
