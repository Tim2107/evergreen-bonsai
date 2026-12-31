import PedigreeHorizon

/-!
# PedigreeHorizonProofs

The general construction on pages 8 and 9: two paths kept side by side,
the quantity that measures their separation, and why waiting for the next
vine always ends. The final contradiction is forced by one residue.
-/

namespace LeanStructural
namespace Horizon

/-- Page 8. A short shoot on the original path and a short shoot on the planted path
keep the planted node equal to multiplier times the original node plus offset. -/
theorem proof_shoot_red
    {multiplier offset original current nextOriginal nextCurrent nextMultiplier nextOffset : Nat}
    (hcurrent : current = multiplier * original + offset)
    (horiginalStep : 3 * nextOriginal + 1 = 2 * original)
    (hcurrentStep : 3 * nextCurrent + 1 = 2 * current)
    (hmult : nextMultiplier = multiplier)
    (hoff : 3 * nextOffset + 1 = 2 * offset + nextMultiplier) :
    nextCurrent = nextMultiplier * nextOriginal + nextOffset :=
  horizon_comparison_shoot hcurrent horiginalStep hcurrentStep (by omega) hoff

/-- Page 8. A short shoot on the original path and a long shoot on the planted path. -/
theorem proof_shoot_green
    {multiplier offset original current nextOriginal nextCurrent nextMultiplier nextOffset : Nat}
    (hcurrent : current = multiplier * original + offset)
    (horiginalStep : 3 * nextOriginal + 1 = 2 * original)
    (hcurrentStep : 3 * nextCurrent + 1 = 4 * current)
    (hmult : nextMultiplier = 2 * multiplier)
    (hoff : 3 * nextOffset + 1 = 4 * offset + nextMultiplier) :
    nextCurrent = nextMultiplier * nextOriginal + nextOffset :=
  horizon_comparison_shoot hcurrent horiginalStep hcurrentStep (by omega) hoff

/-- Page 8. The separation d = offset − multiplier + 1, written without subtraction
as offset + 1 = multiplier + d. -/
def Separated (multiplier offset d : Nat) : Prop := offset + 1 = multiplier + d

/-- Page 9. A short shoot on both paths replaces d by 2 d / 3. -/
theorem proof_d_red
    {multiplier offset d nextMultiplier nextOffset nextD : Nat}
    (hd : Separated multiplier offset d)
    (hmult : nextMultiplier = multiplier)
    (hoff : 3 * nextOffset + 1 = 2 * offset + nextMultiplier)
    (hnext : Separated nextMultiplier nextOffset nextD) :
    3 * nextD = 2 * d := by
  unfold Separated at hd hnext
  omega

/-- Page 9. A long shoot on the planted path gives three times the new d equal to 4 d − 2,
written as 3 nextD + 2 = 4 d. The new value is never zero. -/
theorem proof_d_green
    {multiplier offset d nextMultiplier nextOffset nextD : Nat}
    (hd : Separated multiplier offset d)
    (hmult : nextMultiplier = 2 * multiplier)
    (hoff : 3 * nextOffset + 1 = 4 * offset + nextMultiplier)
    (hnext : Separated nextMultiplier nextOffset nextD) :
    3 * nextD + 2 = 4 * d := by
  unfold Separated at hd hnext
  omega

/-- Page 9. Planting at a vine and taking a long shoot: three times the new d is 16 offset + 6 − 2 nextMultiplier. -/
theorem proof_d_planting
    {offset nextMultiplier nextOffset nextD : Nat}
    (hoff : 3 * nextOffset = 16 * offset + 3 + nextMultiplier)
    (hnext : Separated nextMultiplier nextOffset nextD) :
    3 * nextD + 2 * nextMultiplier = 16 * offset + 6 := by
  unfold Separated at hnext
  omega

/-- Page 9. If the next multiplier is a multiple of four, 16 offset + 6 − 2 nextMultiplier is 6 modulo eight,
so the new d is not zero. -/
theorem proof_planting_d_nonzero
    {offset nextMultiplier nextD : Nat}
    (hfour : nextMultiplier % 4 = 0)
    (h : 3 * nextD + 2 * nextMultiplier = 16 * offset + 6) :
    nextD ≠ 0 := by
  intro hz
  subst hz
  omega

/-- Page 9. A long shoot on the planted path cannot make the new d zero. -/
theorem proof_green_d_nonzero {d nextD : Nat}
    (h : 3 * nextD + 2 = 4 * d) : nextD ≠ 0 := by
  intro hz
  subst hz
  omega

/-- Page 9. A short shoot on both paths makes d zero only from zero. -/
theorem proof_red_d_zero_only_from_zero {d nextD : Nat}
    (h : 3 * nextD = 2 * d) (hz : nextD = 0) : d = 0 := by
  omega

/-- Page 9. Start: after the first planting from the two-short-shoot vine, multiplier 8 and offset 9, so d = 2. -/
theorem proof_start_d : Separated 8 9 2 := by
  unfold Separated
  decide

/-- Page 9. While waiting, the planted path takes a short shoot when the multiplier is 1 modulo three
and the offset is divisible by three, with the original node a short-shoot node. -/
theorem proof_wait_red {multiplier offset original : Nat}
    (hb : offset % 3 = 0) (ha : multiplier % 3 = 1) (hy : original % 3 = 2) :
    (multiplier * original + offset) % 3 = 2 := by
  have : (multiplier * original) % 3 = 2 := by
    rw [Nat.mul_mod, ha, hy]
  omega

/-- Page 9. While waiting, the planted path takes a long shoot when the multiplier is 2 modulo three,
and the next multiplier is then 1 modulo three. -/
theorem proof_wait_green {multiplier offset original nextMultiplier : Nat}
    (hb : offset % 3 = 0) (ha : multiplier % 3 = 2) (hy : original % 3 = 2)
    (hmult : nextMultiplier = 2 * multiplier) :
    (multiplier * original + offset) % 3 = 1 ∧ nextMultiplier % 3 = 1 := by
  have hm : (multiplier * original) % 3 = 1 := by
    rw [Nat.mul_mod, ha, hy]
  omega

/-- Page 9. Once both paths take short shoots, each step spends one factor of three of d. -/
theorem proof_wait_descent {d nextD : Nat} (h : 3 * nextD = 2 * d) (hd : d ≠ 0) :
    nextD < d := by
  omega

/-- Page 9. A nonzero d cannot be divided by three forever: along a chain of short shoots on both paths,
the number of steps is bounded by d. Stated for one step and its consequence that d strictly decreases. -/
theorem proof_no_endless_wait {d nextD : Nat} (h : 3 * nextD = 2 * d) (hnext : nextD ≠ 0) :
    nextD < d ∧ d ≠ 0 := by
  omega

/-- Page 9. After the last update, the planted node after its first long shoot is congruent to the offset.
If three divides the offset, the last limb is asked to be two long shoots, otherwise one. -/
theorem proof_final_residue {multiplier original current offset : Nat}
    (hcurrent : current = multiplier * original + offset) (hv : original % 3 = 0) :
    current % 3 = offset % 3 := by
  rw [hcurrent, Nat.add_mod, Nat.mul_mod, hv, Nat.mul_zero, Nat.zero_mod]
  simp

/-- Page 9. The forced residue contradicts the requested last profile. -/
theorem proof_final_contradiction {current offset : Nat}
    (hres : current % 3 = offset % 3)
    (hrequest : (offset % 3 = 0 ∧ current % 3 = 1) ∨ (offset % 3 ≠ 0 ∧ current % 3 = 0)) :
    False := by
  rcases hrequest with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> omega

/-- Page 7. The seven-limb example: seeds of the first six limbs, the sixth vine, and the planted seed. -/
theorem proof_seven_limb_example :
    4 * 17265464241 + 1 = 69061856965 ∧
    3 * 92082475953 + 1 = 4 * 69061856965 ∧
    92082475953 % 3 = 0 := by
  decide

/-- Page 7. Ten unused shoots leave eleven ternary digits; the next five limbs use nine shoots; two remain. -/
theorem proof_seven_limb_digits : 10 + 1 = 11 ∧ 2 + 4 + 1 + 1 + 1 = 9 ∧ 11 - 9 = 2 := by
  decide

/-- Page 6. The example route GP: row spacing 2^4 · 3^(4−3) = 48. -/
theorem proof_row_spacing_example : (2 ^ 4) * (3 ^ (4 - 3)) = 48 := by
  decide

/-- Page 10. The route formula (4096 x − 811) / 81 has fixed value 811 / 4015, which is not an integer. -/
theorem proof_fixed_value_not_integer (x : Nat) : 4096 * x ≠ 81 * x + 811 := by
  intro h
  have : 4015 * x = 811 := by omega
  have hx : x = 0 ∨ x ≥ 1 := by omega
  rcases hx with h0 | h1
  · subst h0; omega
  · have : 4015 ≤ 4015 * x := Nat.le_mul_of_pos_right _ h1
    omega
/-- Page 7. The seeds of the first six limbs of the seven-limb example. -/
theorem proof_seven_limb_seeds :
    Path [green, green, red, green, red, red, red, green, red, red, green] 3797965 1405065 ∧
    1405065 % 3 = 0 ∧
    Path [red, red] 20255813 9002583 ∧
    9002583 % 3 = 0 ∧
    Path [green, green, green, green] 36010333 113810433 ∧
    113810433 % 3 = 0 ∧
    Path [green] 455241733 606988977 ∧
    606988977 % 3 = 0 ∧
    Path [green] 2427955909 3237274545 ∧
    3237274545 % 3 = 0 ∧
    Path [green] 12949098181 17265464241 ∧
    17265464241 % 3 = 0 ∧
    20255813 = 4 * 5063953 + 1 ∧
    36010333 = 4 * 9002583 + 1 ∧
    455241733 = 4 * 113810433 + 1 ∧
    2427955909 = 4 * 606988977 + 1 ∧
    12949098181 = 4 * 3237274545 + 1 := by
  refine ⟨(Path.long (next := 5063953) (by decide) (Path.long (next := 6751937) (by decide) (Path.short (next := 4501291) (by decide) (Path.long (next := 6001721) (by decide) (Path.short (next := 4001147) (by decide) (Path.short (next := 2667431) (by decide) (Path.short (next := 1778287) (by decide) (Path.long (next := 2371049) (by decide) (Path.short (next := 1580699) (by decide) (Path.short (next := 1053799) (by decide) (Path.long (next := 1405065) (by decide) (Path.stop 1405065)))))))))))),
    by decide,
    (Path.short (next := 13503875) (by decide) (Path.short (next := 9002583) (by decide) (Path.stop 9002583))),
    by decide,
    (Path.long (next := 48013777) (by decide) (Path.long (next := 64018369) (by decide) (Path.long (next := 85357825) (by decide) (Path.long (next := 113810433) (by decide) (Path.stop 113810433))))),
    by decide,
    (Path.long (next := 606988977) (by decide) (Path.stop 606988977)),
    by decide,
    (Path.long (next := 3237274545) (by decide) (Path.stop 3237274545)),
    by decide,
    (Path.long (next := 17265464241) (by decide) (Path.stop 17265464241)),
    by decide,
    by decide, by decide, by decide, by decide, by decide⟩

end Horizon
end LeanStructural
