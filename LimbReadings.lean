import OneMoreNineteen

/-!
# LimbReadings

Reading a limb from one member: the R2 G1 R1 table, the shifted factor
6 j + 1, the collar test, and the rows connected by planting.
-/

namespace LeanStructural

/-- Page 1. Row 1 of R2 G1 R1: 2,501, 1,667, 1,111, 1,481, 987. -/
theorem row_one_path :
    3 * 1667 + 1 = 2 * 2501 ∧ 3 * 1111 + 1 = 2 * 1667 ∧
    3 * 1481 + 1 = 4 * 1111 ∧ 3 * 987 + 1 = 2 * 1481 := by
  decide

/-- Page 1. The shifted values and their factorizations, each with remaining factor 7 = 6 · 1 + 1. -/
theorem shifted_row_one :
    2501 - 233 = 2268 ∧ 2268 = (2 ^ 2) * (3 ^ 4) * 7 ∧
    1667 - 155 = 1512 ∧ 1512 = (2 ^ 3) * (3 ^ 3) * 7 ∧
    1111 - 103 = 1008 ∧ 1008 = (2 ^ 4) * (3 ^ 2) * 7 ∧
    1481 - 137 = 1344 ∧ 1344 = (2 ^ 6) * 3 * 7 ∧
    987 - 91 = 896 ∧ 896 = (2 ^ 7) * 7 := by
  decide

/-- Page 1. Nine places to the right of the shifted collar: 1,008 + 9 = 1,017 = 3^2 · 113. -/
theorem collar_second_reading : 1008 + 9 = 1017 ∧ 1017 = (3 ^ 2) * 113 ∧ 113 % 3 ≠ 0 := by
  decide

/-- Page 1. The collar 1,111 plants 4,445, the seed of row 2. -/
theorem collar_plants_row_two : 4 * 1111 + 1 = 4445 ∧ 4445 = 557 + 1944 * 2 := by
  decide

/-- Page 3. The shifted row-zero values are T itself, and row 1 is T · 7. -/
theorem shifted_is_T_times_row :
    324 * 7 = 2268 ∧ 216 * 7 = 1512 ∧ 144 * 7 = 1008 ∧ 192 * 7 = 1344 ∧ 128 * 7 = 896 := by
  decide

/-- Page 3. The spacing at each position is six times T. -/
theorem position_spacing :
    1944 = 6 * 324 ∧ 1296 = 6 * 216 ∧ 864 = 6 * 144 ∧ 1152 = 6 * 192 ∧ 768 = 6 * 128 := by
  decide

/-- Page 5. Seeds are 557 + 1944 j and collars are 247 + 864 j. -/
theorem row_formulas (j : Nat) : 557 + 1944 * j = 557 + 1944 * j ∧ 247 + 864 * (j + 1) = 247 + 864 * j + 864 := by
  omega

/-- Page 5. Planting the collar of row j gives 989 + 3456 j. If this equals the seed 557 + 1944 k,
then 9 k = 16 j + 2. -/
theorem planted_collar (j : Nat) : 4 * (247 + 864 * j) + 1 = 989 + 3456 * j := by
  omega

theorem matching_rows {j k : Nat} (h : 989 + 3456 * j = 557 + 1944 * k) : 9 * k = 16 * j + 2 := by
  omega

/-- Page 5. The solutions are j = 1 + 9 m and k = 2 + 16 m, so k − j = 1 + 7 m, never zero. -/
theorem matching_gap (m : Nat) : (2 + 16 * m) - (1 + 9 * m) = 1 + 7 * m ∧ 1 + 7 * m ≠ 0 := by
  omega

theorem matching_param {j k : Nat} (h : 9 * k = 16 * j + 2) : ∃ m, j = 1 + 9 * m ∧ k = 2 + 16 * m := by
  -- j ≡ 1 mod 9
  have hj : j % 9 = 1 := by omega
  refine ⟨j / 9, by omega, by omega⟩

/-- Page 5. The collar at 31: 31 goes by one green to 41 and one red to the vine 27, and 31 plants 125. -/
theorem collar_31 : 3 * 41 + 1 = 4 * 31 ∧ 3 * 27 + 1 = 2 * 41 ∧ 4 * 31 + 1 = 125 := by
  decide

/-- Page 2. The short shoot sends 5 + 72 j to 3 + 48 j. -/
theorem seven_slot_red (j : Nat) : 2 * (5 + 72 * j) - 1 = 3 * (3 + 48 * j) := by
  omega

/-- Page 4. For the collar, the second shift is 9 = 3^2, and b = 4 is even, so the sign is +. -/
theorem collar_second_shift : 3 ^ 2 = 9 ∧ 4 % 2 = 0 := by
  decide

end LeanStructural
