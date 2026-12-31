import ThroughPlanting

/-!
# PedigreeRows

The pedigree of a bearer: the odd node each move came from, read backwards
through short shoots, long shoots and plantings. The R2 G1 R1 table has one
limb profile in every row, while the pedigree of the bearer repeats as
short, long, short, planting.
-/

namespace LeanStructural

/-- Seed of row `j` in the R2 G1 R1 table. -/
def pedigreeSeed (j : Nat) : Nat := 557 + 1944 * j

/-- Bearer of row `j`: the seed is the planting of its bearer. -/
def pedigreeBearer (j : Nat) : Nat := (pedigreeSeed j - 1) / 4

/--
The move by which an odd bearer arose, when the node before it is odd.
0 = short shoot, 1 = long shoot, 2 = planting, 3 = no odd node before it.
-/
def bearerOrigin (b : Nat) : Nat :=
  if b % 2 = 0 then 3
  else if ((3 * b + 1) / 2) % 2 = 1 then 0
  else if (3 * b + 1) % 4 = 0 ∧ ((3 * b + 1) / 4) % 2 = 1 then 1
  else if (b - 1) % 4 = 0 ∧ ((b - 1) / 4) % 2 = 1 then 2
  else 3

/-- Doublings used by going back one move: one for a short shoot, two for a long shoot or a planting. -/
def originDoublings (o : Nat) : Nat := if o = 0 then 1 else 2

/-- The odd node before a bearer. -/
def bearerParent (b : Nat) : Nat :=
  let o := bearerOrigin b
  if o = 0 then (3 * b + 1) / 2
  else if o = 1 then (3 * b + 1) / 4
  else (b - 1) / 4

/-- The pedigree of a bearer, read backwards for `depth` moves, as a list of origins. -/
def pedigreeOf : Nat → Nat → List Nat
  | 0, _ => []
  | depth + 1, b => bearerOrigin b :: pedigreeOf depth (bearerParent b)

/-- Total doublings in a pedigree. -/
def pedigreeDoublings (p : List Nat) : Nat :=
  p.foldl (fun acc o => acc + originDoublings o) 0

/-- The six displayed rows: seeds, bearers, and how each bearer arose. -/
theorem displayed_rows :
    pedigreeSeed 0 = 557 ∧ pedigreeBearer 0 = 139 ∧ bearerOrigin 139 = 0 ∧
    pedigreeSeed 1 = 2501 ∧ pedigreeBearer 1 = 625 ∧ bearerOrigin 625 = 1 ∧
    pedigreeSeed 2 = 4445 ∧ pedigreeBearer 2 = 1111 ∧ bearerOrigin 1111 = 0 ∧
    pedigreeSeed 3 = 6389 ∧ pedigreeBearer 3 = 1597 ∧ bearerOrigin 1597 = 2 ∧
    pedigreeSeed 4 = 8333 ∧ pedigreeBearer 4 = 2083 ∧ bearerOrigin 2083 = 0 ∧
    pedigreeSeed 5 = 10277 ∧ pedigreeBearer 5 = 2569 ∧ bearerOrigin 2569 = 1 := by
  decide

/-- The odd nodes before the six displayed bearers. -/
theorem displayed_parents :
    bearerParent 139 = 209 ∧ bearerParent 625 = 469 ∧ bearerParent 1111 = 1667 ∧
    bearerParent 1597 = 399 ∧ bearerParent 2083 = 3125 ∧ bearerParent 2569 = 1927 := by
  decide

/-- Every displayed seed has the limb profile R2 G1 R1 and ends at a vine. -/
theorem displayed_profile :
    (3 * 371 + 1 = 2 * 557 ∧ 3 * 247 + 1 = 2 * 371 ∧ 3 * 329 + 1 = 4 * 247 ∧ 3 * 219 + 1 = 2 * 329 ∧ 219 % 3 = 0) ∧
    (3 * 1667 + 1 = 2 * 2501 ∧ 3 * 1111 + 1 = 2 * 1667 ∧ 3 * 1481 + 1 = 4 * 1111 ∧ 3 * 987 + 1 = 2 * 1481 ∧ 987 % 3 = 0) ∧
    (3 * 2963 + 1 = 2 * 4445 ∧ 3 * 1975 + 1 = 2 * 2963 ∧ 3 * 2633 + 1 = 4 * 1975 ∧ 3 * 1755 + 1 = 2 * 2633 ∧ 1755 % 3 = 0) ∧
    (3 * 4259 + 1 = 2 * 6389 ∧ 3 * 2839 + 1 = 2 * 4259 ∧ 3 * 3785 + 1 = 4 * 2839 ∧ 3 * 2523 + 1 = 2 * 3785 ∧ 2523 % 3 = 0) ∧
    (3 * 5555 + 1 = 2 * 8333 ∧ 3 * 3703 + 1 = 2 * 5555 ∧ 3 * 4937 + 1 = 4 * 3703 ∧ 3 * 3291 + 1 = 2 * 4937 ∧ 3291 % 3 = 0) ∧
    (3 * 6851 + 1 = 2 * 10277 ∧ 3 * 4567 + 1 = 2 * 6851 ∧ 3 * 6089 + 1 = 4 * 4567 ∧ 3 * 4059 + 1 = 2 * 6089 ∧ 4059 % 3 = 0) := by
  decide

/-- The bearer spacing is 486 = 2 · 3^5, twice an odd power of three. -/
theorem bearer_spacing : pedigreeBearer 1 - pedigreeBearer 0 = 486 ∧ 486 = 2 * 3 ^ 5 := by
  decide

/-- The origin of an odd bearer is read from its residue modulo eight. -/
theorem origin_by_residue (b : Nat) (hb : b % 2 = 1) :
    (b % 8 = 3 ∨ b % 8 = 7 → bearerOrigin b = 0) ∧
    (b % 8 = 1 → bearerOrigin b = 1) ∧
    (b % 8 = 5 → bearerOrigin b = 2) := by
  unfold bearerOrigin
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> split <;> try omega
  all_goals (repeat' split) <;> omega

/-- In this table the bearer of row `j` is 139 + 486 j, which is odd. -/
theorem bearer_formula (j : Nat) : pedigreeBearer j = 139 + 486 * j ∧ (139 + 486 * j) % 2 = 1 := by
  unfold pedigreeBearer pedigreeSeed
  omega

/-- The one-move pedigree repeats every four rows: short, long, short, planting. -/
theorem one_move_pattern (j : Nat) :
    (j % 4 = 0 → bearerOrigin (pedigreeBearer j) = 0) ∧
    (j % 4 = 1 → bearerOrigin (pedigreeBearer j) = 1) ∧
    (j % 4 = 2 → bearerOrigin (pedigreeBearer j) = 0) ∧
    (j % 4 = 3 → bearerOrigin (pedigreeBearer j) = 2) := by
  have hf := bearer_formula j
  have ho := origin_by_residue (pedigreeBearer j) (by rw [hf.1]; exact hf.2)
  rw [hf.1] at ho ⊢
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h
  · exact ho.1 (Or.inl (by omega))
  · exact ho.2.1 (by omega)
  · exact ho.1 (Or.inr (by omega))
  · exact ho.2.2 (by omega)

/--
A prescribed pedigree of depth up to three occurs in the first rows of this table,
and the gap between its occurrences is 2 raised to its number of doublings.
Checked for every pedigree that occurs in rows 0 to 63.
-/
def pedigreeSpacingHolds (depth : Nat) : Bool :=
  let rows := List.range 64
  let peds := rows.map (fun j => pedigreeOf depth (pedigreeBearer j))
  peds.all fun p =>
    let hits := rows.filter (fun j => pedigreeOf depth (pedigreeBearer j) = p)
    let d := pedigreeDoublings p
    match hits with
    | [] => false
    | first :: _ =>
      decide (first < 2 ^ d) &&
      (hits.zip hits.tail).all (fun pair => decide (pair.2 = pair.1 + 2 ^ d))

theorem pedigree_spacing_depth_one : pedigreeSpacingHolds 1 = true := by decide
theorem pedigree_spacing_depth_two : pedigreeSpacingHolds 2 = true := by decide
theorem pedigree_spacing_depth_three : pedigreeSpacingHolds 3 = true := by decide

/-- Depth two in this table: the pedigrees and their doublings for rows 0 to 7. -/
theorem depth_two_rows :
    (List.range 8).map (fun j => (pedigreeOf 2 (pedigreeBearer j), pedigreeDoublings (pedigreeOf 2 (pedigreeBearer j)))) =
      [([0, 1], 3), ([1, 2], 4), ([0, 0], 2), ([2, 0], 3), ([0, 2], 3), ([1, 0], 3), ([0, 0], 2), ([2, 2], 4)] := by
  decide

end LeanStructural
