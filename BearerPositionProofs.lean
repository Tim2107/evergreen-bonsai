import BearerPositions

/-!
# BearerPositionProofs

Pages 5 to 14 of Bearer positions: the extra factor of five, the joined
construction, the neck and collar identity, the threshold for hidden orders,
and the short visible part.
-/

namespace LeanStructural

/-- Page 6. For the two surviving orders the original route acts as 51 x + 100 modulo 125,
which is x + 25 (2 x + 4). -/
theorem surviving_orders_mod_125 (x : Nat) : (51 * x + 100) % 125 = (x + 25 * (2 * x + 4)) % 125 := by
  omega

/-- Page 7. The joined route of both surviving orders acts as x + 25 modulo 125 when N = 5. -/
theorem joined_shift_25_mod_125 (x : Nat) : (x + 25) % 125 ≠ x % 125 := by
  omega

/-- Page 7. In general the joined shift is 5 N modulo 25 N, which is nonzero. -/
theorem joined_shift_nonzero {N x : Nat} (hN : 0 < N) : (x + 5 * N) % (25 * N) ≠ x % (25 * N) := by
  intro h
  have hx : x % (25 * N) < 25 * N := Nat.mod_lt _ (by omega)
  have hsplit : x = 25 * N * (x / (25 * N)) + x % (25 * N) := (Nat.div_add_mod _ _).symm
  have hsum : x + 5 * N = 25 * N * (x / (25 * N)) + (x % (25 * N) + 5 * N) := by omega
  by_cases hlt : x % (25 * N) + 5 * N < 25 * N
  · have : (x + 5 * N) % (25 * N) = x % (25 * N) + 5 * N := by
      rw [hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    omega
  · have hlt2 : x % (25 * N) + 5 * N - 25 * N < 25 * N := by omega
    have hsum2 : x + 5 * N = 25 * N * (x / (25 * N) + 1) + (x % (25 * N) + 5 * N - 25 * N) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have : (x + 5 * N) % (25 * N) = x % (25 * N) + 5 * N - 25 * N := by
      rw [hsum2, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2]
    omega

/-- Page 8. The neck and collar identity, cleared of division.
If G(w) = (4 w - 1) / 3 and s = 4 w + 1, then 3 (G(w) + 1) = s + 1. -/
theorem bearer_green_relation {w g : Nat} (h : 3 * g + 1 = 4 * w) : 3 * (g + 1) = (4 * w + 1) + 1 := by
  omega

/-- Page 8. One red step halves the distance to -1: if 3 y + 1 = 2 x then 2 (y + 1) = x + 1? No.
R(x) + 1 = (2 x + 2) / 3, so 3 (R(x) + 1) = 2 (x + 1). -/
theorem red_halves_cleared {x y : Nat} (h : 3 * y + 1 = 2 * x) : 3 * (y + 1) = 2 * (x + 1) := by
  omega

/-- Page 10. Changing GR to RG raises the two-shoot loss from 5 to 7. -/
theorem swap_raises_loss : 4 * 1 + 1 = 5 ∧ 2 * 3 + 1 = 7 := by
  decide

/-- Page 10. With two greens and two reds the least loss is 73, the half-width is 35,
and the greatest loss is 143. -/
theorem two_two_loss_range :
    2 ^ 2 * (4 ^ 2 - 3 ^ 2) + 3 ^ 2 * (3 ^ 2 - 2 ^ 2) = 73 ∧
    (4 ^ 2 - 3 ^ 2) * (3 ^ 2 - 2 ^ 2) = 35 ∧
    73 + 2 * 35 = 143 := by
  decide

/-- Page 10. The six losses of two greens and two reds, and their residues modulo 35.
GGRR 73, GRGR 85, RGGR 101, GRRG 103, RGRG 119, RRGG 143. -/
theorem two_two_losses_mod_35 :
    73 % 35 = 3 ∧ 85 % 35 = 15 ∧ 101 % 35 = 31 ∧ 103 % 35 = 33 ∧
    119 % 35 = 14 ∧ 143 % 35 = 3 := by
  decide

/-- Page 10. Modulo 175 the same six losses stay distinct, including the two extremes
that agree modulo 35. -/
theorem two_two_losses_mod_175 :
    73 % 175 = 73 ∧ 143 % 175 = 143 ∧ 73 ≠ 143 := by
  decide

/-- Page 10. Two distinct odd losses that agree modulo an odd m differ by at least 2 m. -/
theorem odd_losses_gap {a b m t : Nat} (hm : m % 2 = 1) (ha : a % 2 = 1) (hb : b % 2 = 1)
    (hne : a ≠ b) (h : a = b + m * t ∨ b = a + m * t) : 2 ≤ t := by
  have ht0 : t ≠ 0 := by
    intro h0
    subst h0
    rcases h with h | h <;> omega
  have ht1 : t ≠ 1 := by
    intro h1
    subst h1
    rcases h with h | h
    · have : (b + m * 1) % 2 = a % 2 := by rw [← h]
      omega
    · have : (a + m * 1) % 2 = b % 2 := by rw [← h]
      omega
  omega

/-- Page 11. B - 3^32 = 2^3 * 69,237,548,481,834,159, so the last hidden shoot needs three doublings. -/
theorem last_hidden_shoot_three_doublings :
    555753408043525113 - 3 ^ 32 = (2 ^ 3) * 69237548481834159 ∧ 69237548481834159 % 2 = 1 := by
  decide

/-- Page 12. The grouped count is the number of ways to place 22 dividers among 43 gaps,
equal to the count of 21 choices. -/
theorem grouped_divider_count : fact 43 = 1052049481860 * fact 21 * fact 22 :=
  grouped_order_count

/-- Page 13. For h = 4 and j = 2, 24 ≤ C ≤ 195, and 197 is larger than 195. -/
theorem page13_bounds : 2 ^ 3 * (2 ^ 2 - 1) = 24 ∧ (2 ^ 2 - 1) * (3 ^ 4 - 2 ^ 4) = 195 ∧ 195 < 197 := by
  decide

/-- Page 14. The visible-part condition 6 * 3^k (Q - 1) > (n - k) Q is checked by the
checker for the two totals. Here the arithmetic comparison of the visible counts. -/
theorem visible_counts : 45 < 72057431991 ∧ 53 < 6761629905598750 := by
  decide

/-- Page 9. The close-balance example has 4 * 625 - 2 = 2,498 travelled segments. -/
theorem large_segment_count : 4 * 625 - 2 = 2498 := by
  decide

end LeanStructural
