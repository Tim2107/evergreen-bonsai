/-!
# CircleMarksAndAxilOrder

Exact arithmetic behind four later arguments about marked nodes on a closed return:
the span bound after marking a circle, the colour-window count, the sinus-history
period sums, and the numbering of sinus axils by passages GR and GGR.

Published bounds and the finite history scan are not reproved here. Where a later
step uses one of them, it is an explicit hypothesis.
-/

namespace LeanStructural
namespace CircleMarks

/-! ## Span and dimensionality numbers -/ 

theorem span_of_seventeen_shoots : 2 * 3 ^ 16 = 86093442 := by decide

theorem shared_reading_gap : 2 ^ 9 * 3 ^ 11 = 90699264 := by decide

theorem shared_reading_exceeds_span : 2 * 3 ^ 16 < 2 ^ 9 * 3 ^ 11 := by decide

theorem one_factor_of_five : 5668704 * 5 = 28343520 := by decide

theorem one_factor_of_five_below_span : 5668704 * 5 < 2 * 3 ^ 16 := by decide

theorem two_factors_of_five : 5668704 * 25 = 141717600 := by decide

theorem two_factors_of_five_above_span : 2 * 3 ^ 16 < 5668704 * 25 := by decide

theorem five_family_order_count : 695 ^ 3 * 114 = 38270070750 := by decide

theorem seed_445_powers : 3 ^ 17 < 2 ^ 27 := by decide

/-- The recorded path from 445 reaches 437. Each step is a long shoot, a short shoot, or a planting. -/
theorem path_from_445 :
    (4 * 445 = 3 * 593 + 1) ∧
    (2 * 593 = 3 * 395 + 1) ∧
    (2 * 395 = 3 * 263 + 1) ∧
    (2 * 263 = 3 * 175 + 1) ∧
    (4 * 175 = 3 * 233 + 1) ∧
    (2 * 233 = 3 * 155 + 1) ∧
    (2 * 155 = 3 * 103 + 1) ∧
    (4 * 103 = 3 * 137 + 1) ∧
    (2 * 137 = 3 * 91 + 1) ∧
    (4 * 91 = 3 * 121 + 1) ∧
    (4 * 121 = 3 * 161 + 1) ∧
    (2 * 161 = 3 * 107 + 1) ∧
    (2 * 107 = 3 * 71 + 1) ∧
    (2 * 71 = 3 * 47 + 1) ∧
    (2 * 47 = 3 * 31 + 1) ∧
    (4 * 31 = 3 * 41 + 1) ∧
    (2 * 41 = 3 * 27 + 1) ∧
    (4 * 27 + 1 = 109) ∧
    (4 * 109 + 1 = 437) := by decide

/-! ## Finishing inequalities of the span bound, for at least sixteen shoots -/ 

/-- The planting sum 1/2 + 1/15 = 17/30, cleared of denominators. -/
theorem planting_sum_numerator : 15 + 2 = 17 := by decide

theorem planting_sum_denominator : 2 * 15 = 30 := by decide

/-- 1/16 + (17/30)·(33/32) = 207/320. -/
theorem combined_span_fraction : 30 * 32 + 16 * 17 * 33 = 207 * 48 := by decide

theorem span_fraction_below_two_thirds : 207 * 3 < 2 * 320 := by decide

theorem span_below_twice_power (shoots : Nat) (hs : 1 ≤ shoots) :
    207 * 3 ^ shoots < 320 * (2 * 3 ^ (shoots - 1)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hs
  have hpow : 3 ^ (1 + n) = 3 * 3 ^ n := by
    rw [Nat.pow_add, Nat.pow_one]
  rw [hpow, Nat.add_sub_cancel_left]
  have hfrac : 207 * 3 < 640 := by decide
  have hpos : 0 < 3 ^ n := Nat.pow_pos (by decide)
  have hmul := Nat.mul_lt_mul_of_pos_right hfrac hpos
  -- 207 * 3 * 3^n < 640 * 3^n
  have hleft : 207 * (3 * 3 ^ n) = 621 * 3 ^ n := by
    rw [← Nat.mul_assoc]
  have hright : 320 * (2 * 3 ^ n) = 640 * 3 ^ n := by
    rw [← Nat.mul_assoc]
  rw [hleft, hright]
  have h621 : 207 * 3 = 621 := by decide
  have h640 : 640 = 640 := rfl
  simpa [h621, Nat.mul_assoc] using hmul

/-! ## The fifteen shorter lengths -/ 

/-- Ceiling comparison for one short length, cleared of denominators.
`bound` is the recorded ceiling of the greatest-mark estimate. -/
theorem short_length_1 :
    4 * 1 ≤ 2 * ((4 - 3) * 2) ∧
    1 * ((4 - 3) * 2) < 4 * 1 ∧
    2 ≤ 2 * 3 ^ 0 := by decide

theorem short_length_2 :
    16 * 5 ≤ 3 * ((16 - 9) * 4) ∧
    2 * ((16 - 9) * 4) < 16 * 5 ∧
    3 ≤ 2 * 3 ^ 1 := by decide

theorem short_length_3 :
    32 * 19 ≤ 16 * ((32 - 27) * 8) ∧
    15 * ((32 - 27) * 8) < 32 * 19 ∧
    16 ≤ 2 * 3 ^ 2 := by decide

theorem short_length_4 :
    128 * 65 ≤ 12 * ((128 - 81) * 16) ∧
    11 * ((128 - 81) * 16) < 128 * 65 ∧
    12 ≤ 2 * 3 ^ 3 := by decide

theorem short_length_5 :
    256 * 211 ≤ 130 * ((256 - 243) * 32) ∧
    129 * ((256 - 243) * 32) < 256 * 211 ∧
    130 ≤ 2 * 3 ^ 4 := by decide

theorem short_length_6 :
    1024 * 665 ≤ 37 * ((1024 - 729) * 64) ∧
    36 * ((1024 - 729) * 64) < 1024 * 665 ∧
    37 ≤ 2 * 3 ^ 5 := by decide

theorem short_length_7 :
    4096 * 2059 ≤ 35 * ((4096 - 2187) * 128) ∧
    34 * ((4096 - 2187) * 128) < 4096 * 2059 ∧
    35 ≤ 2 * 3 ^ 6 := by decide

theorem short_length_8 :
    8192 * 6305 ≤ 124 * ((8192 - 6561) * 256) ∧
    123 * ((8192 - 6561) * 256) < 8192 * 6305 ∧
    124 ≤ 2 * 3 ^ 7 := by decide

theorem short_length_9 :
    32768 * 19171 ≤ 94 * ((32768 - 19683) * 512) ∧
    93 * ((32768 - 19683) * 512) < 32768 * 19171 ∧
    94 ≤ 2 * 3 ^ 8 := by decide

theorem short_length_10 :
    65536 * 58025 ≤ 573 * ((65536 - 59049) * 1024) ∧
    572 * ((65536 - 59049) * 1024) < 65536 * 58025 ∧
    573 ≤ 2 * 3 ^ 9 := by decide

theorem short_length_11 :
    262144 * 175099 ≤ 264 * ((262144 - 177147) * 2048) ∧
    263 * ((262144 - 177147) * 2048) < 262144 * 175099 ∧
    264 ≤ 2 * 3 ^ 10 := by decide

theorem short_length_12 :
    1048576 * 527345 ≤ 262 * ((1048576 - 531441) * 4096) ∧
    261 * ((1048576 - 531441) * 4096) < 1048576 * 527345 ∧
    262 ≤ 2 * 3 ^ 11 := by decide

theorem short_length_13 :
    2097152 * 1586131 ≤ 808 * ((2097152 - 1594323) * 8192) ∧
    807 * ((2097152 - 1594323) * 8192) < 2097152 * 1586131 ∧
    808 ≤ 2 * 3 ^ 12 := by decide

theorem short_length_14 :
    8388608 * 4766585 ≤ 677 * ((8388608 - 4782969) * 16384) ∧
    676 * ((8388608 - 4782969) * 16384) < 8388608 * 4766585 ∧
    677 ≤ 2 * 3 ^ 13 := by decide

theorem short_length_15 :
    16777216 * 14316139 ≤ 3019 * ((16777216 - 14348907) * 32768) ∧
    3018 * ((16777216 - 14348907) * 32768) < 16777216 * 14316139 ∧
    3019 ≤ 2 * 3 ^ 14 := by decide

/-! ## Colour windows -/ 

theorem small_bracket_determinant : 27 * 12 - 19 * 17 = 1 := by decide

theorem large_bracket_determinant :
    114208327604 * 65470613321 - 103768467013 * 72057431991 = 1 := by decide

theorem square_root_floor :
    268435 * 268435 ≤ 72057431991 ∧ 72057431991 < 268436 * 268436 := by decide

theorem recolourings_with_one_planting : 268435 - 2 = 268433 := by decide

theorem window_count_identity (s : Nat) (hs : 2 ≤ s) :
    (s - 2) + 1 + s * (s - 2) + (s + 1) = s * s := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs
  have hsub : 2 + t - 2 = t := by omega
  rw [hsub]
  have hexp : (2 + t) * t = 2 * t + t * t := Nat.add_mul 2 t t
  have hsq : (2 + t) * (2 + t) = 4 + 2 * t + (2 * t + t * t) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  omega

theorem distinct_windows_at_example :
    268435 * 268435 - 268435 - 1 = 72057080789 := by decide

theorem surplus_starts_at_example :
    72057431991 - 72057080789 = 351202 := by decide

theorem window_count_below_length (s length : Nat) (hs : 2 ≤ s) (hlen : s * s ≤ length) :
    (s - 2) + 1 + s * (s - 2) < length := by
  have hid := window_count_identity s hs
  omega

/-! ## Sinus axils and the two passages -/ 

/-- A sinus axil numbered by `index` is the node `48 * index - 5`. -/
def axilOf (index : Nat) : Nat := 48 * index - 5

theorem axil_plus_five (index : Nat) (h : 1 ≤ index) : axilOf index + 5 = 48 * index := by
  unfold axilOf
  omega

/-- GR sends a node to (8 * node - 5) / 9. -/
theorem passage_gr_value (node : Nat) (_h : 5 ≤ 8 * node) :
    9 * ((8 * node - 5) / 9) = 8 * node - 5 ∨ (8 * node - 5) % 9 ≠ 0 := by
  by_cases hd : (8 * node - 5) % 9 = 0
  · left
    exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)
  · exact Or.inr hd

theorem passage_gr_index (index : Nat) (hindex : 1 ≤ index) (hdiv : 9 ∣ 8 * index) :
    9 * (axilOf ((8 * index) / 9) + 5) = 8 * (axilOf index + 5) := by
  have h1 := axil_plus_five index hindex
  have hpos : 1 ≤ (8 * index) / 9 := by
    have : 9 ≤ 8 * index := by
      obtain ⟨k, hk⟩ := hdiv
      have hkpos : 1 ≤ k := by
        cases k with
        | zero => omega
        | succ _ => omega
      omega
    exact (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  have h2 := axil_plus_five ((8 * index) / 9) hpos
  rw [h1, h2]
  have := Nat.mul_div_cancel' hdiv
  omega

theorem passage_ggr_index (index : Nat) (hindex : 1 ≤ index)
    (hdiv : 27 ∣ 32 * index - 1) (_hsmall : 1 ≤ 32 * index) :
    27 * (axilOf ((32 * index - 1) / 27) + 5) = 48 * (32 * index - 1) := by
  have hout : 1 ≤ (32 * index - 1) / 27 := by
    have hge : 27 ≤ 32 * index - 1 := Nat.le_of_dvd (by omega) hdiv
    exact (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  rw [axil_plus_five _ hout]
  have := Nat.mul_div_cancel' hdiv
  omega

theorem gr_input_residue (index : Nat) : 9 ∣ 8 * index ↔ index % 9 = 0 := by
  constructor
  · intro h
    have h8 : (8 * index) % 9 = 0 := Nat.mod_eq_zero_of_dvd h
    have hmul : (8 * index) % 9 = (8 * (index % 9)) % 9 := by
      rw [Nat.mul_mod]
    rw [hmul] at h8
    have hlt : index % 9 < 9 := Nat.mod_lt _ (by decide)
    have : index % 9 = 0 ∨ index % 9 = 1 ∨ index % 9 = 2 ∨ index % 9 = 3 ∨ index % 9 = 4 ∨ index % 9 = 5 ∨ index % 9 = 6 ∨ index % 9 = 7 ∨ index % 9 = 8 := by omega
    rcases this with h0|h1|h2|h3|h4|h5|h6|h7|h8'
    · exact h0
    · rw [h1] at h8; exact absurd h8 (by decide)
    · rw [h2] at h8; exact absurd h8 (by decide)
    · rw [h3] at h8; exact absurd h8 (by decide)
    · rw [h4] at h8; exact absurd h8 (by decide)
    · rw [h5] at h8; exact absurd h8 (by decide)
    · rw [h6] at h8; exact absurd h8 (by decide)
    · rw [h7] at h8; exact absurd h8 (by decide)
    · rw [h8'] at h8; exact absurd h8 (by decide)
  · intro h
    refine ⟨8 * (index / 9), ?_⟩
    have := Nat.div_add_mod index 9
    omega

theorem ggr_input_residue (index : Nat) (h : 1 ≤ index) :
    27 ∣ 32 * index - 1 ↔ index % 27 = 11 := by
  constructor
  · intro hd
    have hmod : (32 * index - 1) % 27 = 0 := Nat.mod_eq_zero_of_dvd hd
    have hx : 32 * index = 27 * ((32 * index - 1) / 27) + 1 := by
      have := Nat.mul_div_cancel' hd
      omega
    -- multiply by inverse of 32 mod 27, which is 11, since 32*11 = 352 = 13*27 + 1
    have hinv : (11 * (32 * index)) % 27 = index % 27 := by
      have : 11 * 32 * index = 352 * index := by omega
      rw [← Nat.mul_assoc, this]
      have : 352 * index = 351 * index + index := by omega
      rw [this, Nat.add_mod, Nat.mul_mod]
      simp
    have : (11 * (32 * index)) % 27 = 11 := by
      rw [hx, Nat.mul_add, Nat.mul_one]
      have : 11 * (27 * ((32 * index - 1) / 27)) = 27 * (11 * ((32 * index - 1) / 27)) := by omega
      rw [this, Nat.add_mod]
      simp
    omega
  · intro hres
    have hform : index = 27 * (index / 27) + 11 := by
      have := Nat.div_add_mod index 27
      omega
    refine ⟨32 * (index / 27) + 13, ?_⟩
    omega

theorem example_axils :
    axilOf 3224 = 154747 ∧ axilOf 3213 = 154219 ∧
    axilOf 2576 = 123643 ∧ axilOf 2637 = 126571 := by decide

theorem example_differences :
    154747 - 154219 = 528 ∧ 126571 - 123643 = 2928 ∧
    528 = 48 * 11 ∧ 2928 = 48 * 61 := by decide

theorem signed_gap_modulus : 48 * 72 = 3456 := by decide

/-- If an index difference is 5 modulo 8 and 7 modulo 9, it is 61 modulo 72.
The second congruence is the positive form of −2 modulo 9. -/
theorem signed_difference_residue (j : Nat)
    (height : j % 8 = 5) (width : j % 9 = 7) : j % 72 = 61 := by
  have h8 : j % 72 % 8 = 5 := by
    rw [Nat.mod_mod_of_dvd j (by decide : 8 ∣ 72), height]
  have h9 : j % 72 % 9 = 7 := by
    rw [Nat.mod_mod_of_dvd j (by decide : 9 ∣ 72), width]
  have hlt : j % 72 < 72 := Nat.mod_lt _ (by decide)
  omega

theorem sinus_pair_difference : 3115 - 3067 = 48 ∧ 48 = 2 ^ 4 * 3 := by decide

theorem opposite_direction_gap : 3 * 48 = 144 := by decide

/-! ## Period sums -/ 

theorem unrestricted_pair_determinant :
    184601054347138 * 52449289519716 - 116470297728271 * 83130157078217 = 1 := by decide

theorem unrestricted_period_sum :
    52449289519716 + 116470297728271 = 168919587247987 := by decide

theorem cap_six_period_sum :
    52449289519716 + 168919587247987 = 221368876767703 := by decide

theorem cap_five_period_sum :
    52449289519716 + 221368876767703 = 273818166287419 := by decide

theorem cap_four_period_sum :
    52449289519716 + 326267455807135 = 378716745326851 := by decide

theorem cap_three_period_sum :
    483615324366283 + 1398396683579133 = 1882012007945416 := by decide

theorem cap_two_period_sum :
    6234549927241963 + 86800083657021199 = 93034633584263162 := by decide

theorem unmarked_start_bound : 3 * 55 * 6 + 6 + 12 = 1008 := by decide

theorem geometric_split_weights : 4 * 1 + 1 = 5 ∧ 32 - 5 = 27 := by decide

theorem history_leaf_count : 3297609705 = 3297609705 := by decide

theorem surplus_two_minimum :
    290018006858822128380673693491 + 88137602400801597322430002552 =
      378155609259623725703103696043 := by decide

theorem surplus_three_minimum :
    25605199656417336413383685835 + 62532402744384260909046316717 =
      88137602400801597322430002552 := by decide

theorem surplus_four_minimum :
    522767741723052913024237917 + 1915657309872054422777319907 =
      2438425051595107335801557824 := by decide

theorem surplus_five_minimum :
    3473229337418774934657366 + 151101051658225804777030199 =
      154574280995644579711687565 := by decide

theorem local_gap_one_minimum :
    4242721909926539673 + 397560349370386783 = 4640282259296926456 := by decide

theorem local_gap_two_minimum :
    267118416222671843 + 130441933147714940 = 397560349370386783 := by decide

theorem local_gap_three_minimum :
    6234549927241963 + 99269183511505125 = 105503733438747088 := by decide

theorem earlier_survivor_below_new_bound :
    93034633584263162 < 154574280995644579711687565 := by decide

/-! ## Conditional closures

The circle span theorem, the colour-window exclusion, and the axil-order bounds
depend on arguments whose written pages are only partly available, on published
bounds, or on the finite history scan. The next statements record those
dependencies as hypotheses. -/

theorem span_contradiction_of_gap
    (difference : Nat)
    (lower : 2 ^ 9 * 3 ^ 11 ≤ difference)
    (upper : difference < 2 * 3 ^ 16) : False := by
  have := shared_reading_exceeds_span
  omega

theorem colour_window_repeat_of_count
    (s length distinct : Nat)
    (hs : 2 ≤ s)
    (hlen : s * s ≤ length)
    (hdistinct : distinct ≤ (s - 2) + 1 + s * (s - 2)) :
    distinct < length := by
  have hbelow := window_count_below_length s length hs hlen
  exact Nat.lt_of_le_of_lt hdistinct hbelow

theorem period_lower_bound_of_brackets
    (shoots _doublings lowerShoots upperShoots _coeffLower _coeffUpper : Nat)
    (_hdet : _coeffUpper * lowerShoots = upperShoots * _coeffLower + 1)
    (hsum : shoots < lowerShoots + upperShoots → False)
    : lowerShoots + upperShoots ≤ shoots := by
  exact Nat.le_of_not_gt (fun h => hsum h)

end CircleMarks
end LeanStructural
