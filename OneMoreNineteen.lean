import BearerPositionProofs

/-!
# OneMoreNineteen

One more factor of 19: the three green splits, the two vine-tip gap, the
difference of two orders, the small label case, and the seven-node pattern.
-/

namespace LeanStructural

/-- Page 1. The three splits have the same totals: 64 greens, and reds 25 and 23. -/
theorem three_splits_same_totals :
    51 + 13 = 64 ∧ 33 + 31 = 64 ∧ 15 + 49 = 64 ∧ 25 + 23 = 48 := by
  decide

/-- Page 1. The shifts modulo 361 are 0, 19 and 38, that is 19 j for j = 0, 1, 2. -/
theorem split_shifts : 19 * 0 = 0 ∧ 19 * 1 = 19 ∧ 19 * 2 = 38 := by
  decide

/-- Page 1. Of the 63 splits, 60 fail modulo 19, 2 fail modulo 361, and 1 fails at 3,037,217. -/
theorem split_counts : 60 + 2 + 1 = 63 := by
  decide

/-- Page 2. The route has 112 shoots and 178 doublings. -/
theorem stand_totals : 64 + 25 + 23 = 112 ∧ 2 * 64 + 25 + 23 + 2 = 178 := by
  decide

/-- Page 3. The two losses 13,015 and 14,935 differ by 1,920 = 2^7 · 3 · 5. -/
theorem order_difference : 14935 - 13015 = 1920 ∧ 1920 = (2 ^ 7) * 3 * 5 := by
  decide

/-- Page 4. The two vine-tip gap is 698,377,680 = 18 · 8 · 3 · 5 · 7 · 11 · 13 · 17 · 19. -/
theorem two_vine_gap :
    792397501 - 94019821 = 698377680 ∧
    698377680 = 18 * (8 * 3 * 5 * 7 * 11 * 13 * 17 * 19) := by
  decide

/-- Page 4. The gap has exactly one factor of 19. -/
theorem two_vine_gap_one_nineteen : 698377680 % 19 = 0 ∧ 698377680 % (19 * 19) ≠ 0 := by
  decide

/-- Page 4. The composed map is (2048 x - 665) / 243. At the example seed the image is 792,397,501. -/
theorem two_vine_map : 2048 * 94019821 = 243 * 792397501 + 665 := by
  decide

/-- Page 4. The gap formula 95 (19 x - 7) / 243 at the example seed. -/
theorem two_vine_gap_formula : 243 * 698377680 = 95 * (19 * 94019821 - 7) := by
  decide

/-- Page 4. For every integer seed, 19 x - 7 is not divisible by 19. -/
theorem nineteen_x_minus_seven (x : Nat) (hx : 1 ≤ x) : (19 * x - 7) % 19 ≠ 0 := by
  omega

/-- Page 6. Five grouped shoots and eleven doublings give 210 ordered lists:
binomial(10, 4) = 210, written with factorials. -/
theorem grouped_lists_210 : fact 10 = 210 * fact 4 * fact 6 := by
  decide

/-- Page 6. M = 2^11 - 3^5 = 1805 = 5 · 361. -/
theorem small_denominator : 2 ^ 11 - 3 ^ 5 = 1805 ∧ 1805 = 5 * 361 := by
  decide

/-- Page 6. The label table. Previous label is the odd part of 3 q + 5. -/
theorem label_table :
    3 * 1 + 5 = (2 ^ 3) * 1 ∧ 3 * 5 + 5 = (2 ^ 2) * 5 ∧ 3 * 7 + 5 = (2 ^ 1) * 13 ∧
    3 * 11 + 5 = (2 ^ 1) * 19 ∧ 3 * 13 + 5 = (2 ^ 2) * 11 ∧ 3 * 17 + 5 = (2 ^ 3) * 7 ∧
    3 * 19 + 5 = (2 ^ 1) * 31 ∧ 3 * 23 + 5 = (2 ^ 1) * 37 := by
  decide

/-- Page 8. The two inserted stretches have slope -1 modulo 361, since the growth and the division sum to 361. -/
theorem inserted_stretches : 216 + 145 = 361 ∧ 143 + 218 = 361 := by
  decide

/-- Page 8. The two lists have losses 989 and 1,711, differing by 722 = 2 · 361. -/
theorem list_gap : 1711 - 989 = 722 ∧ 722 = 2 * 361 := by
  decide

/-- The seven-node pattern with the seed in position five: type 2 gives seed = 5 + 8 j. -/
theorem pattern_type_two (j : Nat) : (5 + 8 * j) % 8 = 5 := by
  omega

/-- Superimposing type 3 gives seed = 5 + 72 j. -/
theorem pattern_type_three (j : Nat) : (5 + 72 * j) % 72 = 5 := by
  omega

/-- The short shoot sends 5 + 72 j to 3 + 48 j, always a vine (3 modulo 4). -/
theorem pattern_red_to_vine (j : Nat) :
    2 * (5 + 72 * j) - 1 = 3 * (3 + 48 * j) ∧ (3 + 48 * j) % 4 = 3 := by
  omega

/-- The product of the recoverable moduli 8, 9, 5 and 7 is 2,520. -/
theorem superimposed_modulus : 8 * 9 * 5 * 7 = 2520 := by
  decide

/-- Euler's totient of a prime power, for the listed cases:
(2-1)·2^2 = 4, (3-1)·3 = 6, (5-1) = 4, (7-1) = 6, (11-1) = 10. -/
theorem totient_lengths :
    (2 - 1) * 2 ^ 2 = 4 ∧ (3 - 1) * 3 = 6 ∧ 5 - 1 = 4 ∧ 7 - 1 = 6 ∧ 11 - 1 = 10 := by
  decide

end LeanStructural
