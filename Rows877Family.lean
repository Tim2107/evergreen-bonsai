import JointProfileReconstruction

/-!
# Rows877Family

Pure `Nat` formalization (0 sorry, standard axioms only).

The family `877 + 3072 * j`, `j ≥ 0`, and its place in the stands.

* Every member is the seed planted by the vine of an `R_2 G_1 R_1` limb:
  seed `557 + 1944 j`, then two short shoots to `371 + 1296 j` and `247 + 864 j`,
  one long shoot to `329 + 1152 j`, one short shoot to the vine `219 + 768 j`,
  and planting gives `877 + 3072 j`.
* Ten ordinary steps, where an odd step is `(3x + 1) / 2` and an even step halves,
  take `877 + 3072 j` to `209 + 729 j`.
* Row indices `16 k + 2` and `9 k + 1`: `7 j + 2` changes from `16 * (7 k + 1)` to
  `9 * (7 k + 1)`, so four factors of two are traded for two factors of three.
  The two family members meet: six steps from the smaller row and ten steps from the
  larger row reach the same node `209 + 729 * (16 k + 2)`.
* The example row `54 = 18 + 36`: three plantings from `1391` give `89045`, and
  `89045` lies on the forward path of the member of row `54`.

The published sufficiency theorem for arithmetic progressions is not formalized and is
not needed for these identities.
-/

namespace LeanStructural

/-- One ordinary step: halve an even number, otherwise `(3x + 1) / 2`. -/
def rows877Step (x : Nat) : Nat :=
  if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- Iterate the ordinary step. -/
def rows877Iterate : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => rows877Iterate n (rows877Step x)

/-- Family member at row index `j`. -/
def rows877Member (j : Nat) : Nat := 877 + 3072 * j

/-- Seed of the `R_2 G_1 R_1` limb whose vine plants the family member. -/
def rows877Seed (j : Nat) : Nat := 557 + 1944 * j

/-- Vine of that limb. -/
def rows877Vine (j : Nat) : Nat := 219 + 768 * j

/-- The limb walk: seed, two short shoots, one long shoot, one short shoot, vine. -/
theorem rows877_limb_walk (j : Nat) :
    shortShootRaw (rows877Seed j) = 371 + 1296 * j ∧
    shortShootRaw (371 + 1296 * j) = 247 + 864 * j ∧
    longShootRaw (247 + 864 * j) = 329 + 1152 * j ∧
    shortShootRaw (329 + 1152 * j) = rows877Vine j := by
  unfold shortShootRaw longShootRaw rows877Seed rows877Vine
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- The colours along the limb are short, short, long, short, and the vine is a vine. -/
theorem rows877_limb_colours (j : Nat) :
    rows877Seed j % 3 = 2 ∧ (371 + 1296 * j) % 3 = 2 ∧ (247 + 864 * j) % 3 = 1 ∧
    (329 + 1152 * j) % 3 = 2 ∧ rows877Vine j % 3 = 0 := by
  unfold rows877Seed rows877Vine
  omega

/-- The seed is a seed. -/
theorem rows877Seed_isSeed (j : Nat) : isSeed (rows877Seed j) := by
  unfold isSeed rows877Seed
  omega

/-- Planting from the vine gives the family member. -/
theorem rows877_planting (j : Nat) : sprout (rows877Vine j) = rows877Member j := by
  unfold sprout rows877Vine rows877Member
  omega

/-- The ordinary step on an odd number. -/
theorem rows877Step_odd {x : Nat} (h : x % 2 = 1) : rows877Step x = (3 * x + 1) / 2 := by
  unfold rows877Step
  rw [ite_eq_right (by omega)]

/-- The ordinary step on an even number. -/
theorem rows877Step_even {x : Nat} (h : x % 2 = 0) : rows877Step x = x / 2 := by
  unfold rows877Step
  rw [ite_eq_left h]

/-- Ten ordinary steps take the family member to `209 + 729 j`. -/
theorem rows877_ten_steps (j : Nat) :
    rows877Iterate 10 (rows877Member j) = 209 + 729 * j := by
  have s1 : rows877Step (877 + 3072 * j) = 1316 + 4608 * j := by
    rw [rows877Step_odd (by omega)]; omega
  have s2 : rows877Step (1316 + 4608 * j) = 658 + 2304 * j := by
    rw [rows877Step_even (by omega)]; omega
  have s3 : rows877Step (658 + 2304 * j) = 329 + 1152 * j := by
    rw [rows877Step_even (by omega)]; omega
  have s4 : rows877Step (329 + 1152 * j) = 494 + 1728 * j := by
    rw [rows877Step_odd (by omega)]; omega
  have s5 : rows877Step (494 + 1728 * j) = 247 + 864 * j := by
    rw [rows877Step_even (by omega)]; omega
  have s6 : rows877Step (247 + 864 * j) = 371 + 1296 * j := by
    rw [rows877Step_odd (by omega)]; omega
  have s7 : rows877Step (371 + 1296 * j) = 557 + 1944 * j := by
    rw [rows877Step_odd (by omega)]; omega
  have s8 : rows877Step (557 + 1944 * j) = 836 + 2916 * j := by
    rw [rows877Step_odd (by omega)]; omega
  have s9 : rows877Step (836 + 2916 * j) = 418 + 1458 * j := by
    rw [rows877Step_even (by omega)]; omega
  have s10 : rows877Step (418 + 1458 * j) = 209 + 729 * j := by
    rw [rows877Step_even (by omega)]; omega
  simp only [rows877Iterate, rows877Member, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10]

/-! ## Row indices `16 k + 2` and `9 k + 1` -/

/-- `7 * (16 k + 2) + 2 = 16 * (7 k + 1)`. -/
theorem rows877_index_larger (k : Nat) : 7 * (16 * k + 2) + 2 = 16 * (7 * k + 1) := by
  omega

/-- `7 * (9 k + 1) + 2 = 9 * (7 k + 1)`. -/
theorem rows877_index_smaller (k : Nat) : 7 * (9 * k + 1) + 2 = 9 * (7 * k + 1) := by
  omega

/-- The exchange: the larger index carries four more factors of two, and the smaller index
carries two more factors of three, relative to the common factor `7 k + 1`. -/
theorem rows877_index_exchange (k : Nat) :
    7 * (16 * k + 2) + 2 = 2 ^ 4 * (7 * k + 1) ∧
    7 * (9 * k + 1) + 2 = 3 ^ 2 * (7 * k + 1) := by
  constructor <;> omega

/-- The smaller index is strictly smaller. -/
theorem rows877_index_smaller_lt (k : Nat) : 9 * k + 1 < 16 * k + 2 := by
  omega

/-- Six ordinary steps from the member of row `9 k + 1` reach `209 + 729 * (16 k + 2)`. -/
theorem rows877_smaller_row_six_steps (k : Nat) :
    rows877Iterate 6 (rows877Member (9 * k + 1)) = 209 + 729 * (16 * k + 2) := by
  have s1 : rows877Step (877 + 3072 * (9 * k + 1)) = 1316 + 4608 * (9 * k + 1) := by
    rw [rows877Step_odd (by omega)]; omega
  have s2 : rows877Step (1316 + 4608 * (9 * k + 1)) = 658 + 2304 * (9 * k + 1) := by
    rw [rows877Step_even (by omega)]; omega
  have s3 : rows877Step (658 + 2304 * (9 * k + 1)) = 329 + 1152 * (9 * k + 1) := by
    rw [rows877Step_even (by omega)]; omega
  have s4 : rows877Step (329 + 1152 * (9 * k + 1)) = 494 + 1728 * (9 * k + 1) := by
    rw [rows877Step_odd (by omega)]; omega
  have s5 : rows877Step (494 + 1728 * (9 * k + 1)) = 247 + 864 * (9 * k + 1) := by
    rw [rows877Step_even (by omega)]; omega
  have s6 : rows877Step (247 + 864 * (9 * k + 1)) = 209 + 729 * (16 * k + 2) := by
    rw [rows877Step_odd (by omega)]; omega
  simp only [rows877Iterate, rows877Member, s1, s2, s3, s4, s5, s6]

/-- The two rows meet: ten steps from row `16 k + 2` and six steps from row `9 k + 1`
reach the same node. -/
theorem rows877_rows_meet (k : Nat) :
    rows877Iterate 10 (rows877Member (16 * k + 2)) =
      rows877Iterate 6 (rows877Member (9 * k + 1)) := by
  rw [rows877_ten_steps, rows877_smaller_row_six_steps]

/-! ## The example row 54 -/

/-- Three plantings from `1391` give `89045`. -/
theorem rows877_three_plantings_1391 : sprout (sprout (sprout 1391)) = 89045 := by
  decide

/-- `89045` lies twelve ordinary steps after the member of row `54`. -/
theorem rows877_row_54_reaches_89045 :
    rows877Iterate 12 (rows877Member 54) = 89045 := by
  decide

/-- Row `54` belongs to the progression `18 + 36 k`. -/
theorem rows877_row_54_in_progression : 54 = 18 + 36 * 1 := by
  decide

/-- The residues modulo `3 ^ 13` that are not divisible by three number `1,062,882`. -/
theorem rows877_residue_count_mod_three_pow_thirteen :
    3 ^ 13 - 3 ^ 12 = 1062882 := by
  decide

end LeanStructural
