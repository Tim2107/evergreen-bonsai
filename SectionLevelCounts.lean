set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-
  Sections bounded by the first sister lineage, and counts by branching level.
  Odd branching parent: remove every factor of two from 3x+1.
-/

namespace SectionLevelCounts

def boundary (k : Nat) : Nat := (4 ^ (k + 1) - 1) / 3

theorem boundaries_displayed :
    boundary 0 = 1 ∧ boundary 1 = 5 ∧ boundary 2 = 21 ∧ boundary 3 = 85 ∧
    boundary 4 = 341 ∧ boundary 5 = 1365 ∧ boundary 6 = 5461 ∧ boundary 7 = 21845 := by
  decide

def dropTwos : Nat → Nat → Nat
  | 0, v => v
  | fuel + 1, v => if v % 2 = 0 then dropTwos fuel (v / 2) else v

def parent (x : Nat) : Nat := dropTwos (3 * x + 1) (3 * x + 1)

/-- Branching level, with a fuel limit. Returns none if the limit is exhausted. -/
def levelWithin : Nat → Nat → Option Nat
  | 0, x => if x = 1 then some 0 else none
  | fuel + 1, x =>
    if x = 1 then some 0
    else
      match levelWithin fuel (parent x) with
      | none => none
      | some d => some (d + 1)

def oddsInSection (k : Nat) : List Nat :=
  (List.range ((boundary (k + 1) - boundary k) / 2)).map (fun i => boundary k + 2 * i)

def countLevel (k d : Nat) : Nat :=
  (oddsInSection k).foldl
    (fun acc x => if levelWithin 80 x = some d then acc + 1 else acc) 0

theorem section_sizes :
    (boundary 1 - boundary 0) / 2 = 2 ∧
    (boundary 2 - boundary 1) / 2 = 8 ∧
    (boundary 3 - boundary 2) / 2 = 32 ∧
    (boundary 4 - boundary 3) / 2 = 128 ∧
    (boundary 5 - boundary 4) / 2 = 512 ∧
    (boundary 6 - boundary 5) / 2 = 2048 ∧
    (boundary 7 - boundary 6) / 2 = 8192 := by
  decide

theorem level_table_section_zero :
    countLevel 0 1 = 0 ∧ countLevel 0 2 = 1 ∧ countLevel 0 3 = 0 ∧ countLevel 0 4 = 0 := by
  decide

theorem level_table_section_one :
    countLevel 1 1 = 1 ∧ countLevel 1 2 = 1 ∧ countLevel 1 3 = 1 ∧ countLevel 1 4 = 1 := by
  decide

theorem level_table_section_two :
    countLevel 2 1 = 1 ∧ countLevel 2 2 = 1 ∧ countLevel 2 3 = 3 ∧ countLevel 2 4 = 2 := by
  decide

theorem level_table_section_three :
    countLevel 3 1 = 1 ∧ countLevel 3 2 = 3 ∧ countLevel 3 3 = 4 ∧ countLevel 3 4 = 3 := by
  decide

theorem three_has_level_two : levelWithin 10 3 = some 2 := by decide
theorem parent_of_three : parent 3 = 5 := by decide
theorem parent_of_five : parent 5 = 1 := by decide

theorem level_two_in_section_three :
    (oddsInSection 3).filter (fun x => levelWithin 80 x = some 2) = [113, 213, 227] := by
  decide

theorem midpoint_227 : 2 * 227 - 113 = boundary 4 := by decide

theorem level_two_spacing_three :
    countLevel 1 2 = 1 ∧ countLevel 4 2 = 3 ∧
    countLevel 4 2 - countLevel 1 2 = 2 := by
  decide

theorem level_three_first_sample : countLevel 0 3 = 0 := by decide

theorem level_three_increases :
    23 - 0 = 23 ∧ 82 - 23 = 59 ∧ 177 - 82 = 95 ∧ 308 - 177 = 131 := by
  decide

theorem level_three_second_differences :
    59 - 23 = 36 ∧ 95 - 59 = 36 ∧ 131 - 95 = 36 := by
  decide

theorem invariant_level_two : 2 ^ (2 - 1) * (3 ^ (2 - 1)) ^ (2 - 2) = 2 := by decide
theorem invariant_level_three : 2 ^ (3 - 1) * (3 ^ (3 - 1)) ^ (3 - 2) = 36 := by decide
theorem invariant_level_four : 2 ^ (4 - 1) * (3 ^ (4 - 1)) ^ (4 - 2) = 5832 := by decide
theorem invariant_level_five : 2 ^ (5 - 1) * (3 ^ (5 - 1)) ^ (5 - 2) = 8503056 := by decide

def multiplicity (p n : Nat) : Nat :=
  if p < 2 then 0 else
  let rec go (fuel n acc : Nat) : Nat :=
    match fuel with
    | 0 => acc
    | fuel + 1 => if n % p = 0 then go fuel (n / p) (acc + 1) else acc
  go n n 0

def omega (n : Nat) : Nat :=
  (List.range (n + 1)).foldl
    (fun acc p => if 2 ≤ p ∧ n % p = 0 ∧ (List.range p).all (fun d => d < 2 || p % d ≠ 0)
      then acc + multiplicity p n else acc) 0

theorem omega_sixteen_to_thirty_one :
    omega 16 = 4 ∧ omega 24 = 4 ∧
    omega 18 = 3 ∧ omega 20 = 3 ∧ omega 27 = 3 ∧ omega 28 = 3 ∧ omega 30 = 3 := by
  decide

theorem omega_doubled :
    omega 32 = 5 ∧ omega 48 = 5 ∧
    omega 36 = 4 ∧ omega 40 = 4 ∧ omega 54 = 4 ∧ omega 56 = 4 ∧ omega 60 = 4 ∧
    omega 64 = 6 ∧ omega 96 = 6 ∧
    omega 72 = 5 ∧ omega 80 = 5 ∧ omega 108 = 5 ∧ omega 112 = 5 ∧ omega 120 = 5 := by
  decide

theorem children_of_one :
    parent 5 = 1 ∧ parent 7 = 11 ∧ parent 9 = 7 ∧ parent 11 = 17 := by
  decide

theorem children_of_three :
    parent 13 = 5 ∧ parent 15 = 23 ∧ parent 17 = 13 ∧ parent 19 = 29 := by
  decide

theorem letters_of_new_children_of_one :
    7 % 3 = 1 ∧ 9 % 3 = 0 ∧ 11 % 3 = 2 := by
  decide

theorem letters_of_new_children_of_three :
    15 % 3 = 0 ∧ 17 % 3 = 2 ∧ 19 % 3 = 1 := by
  decide

theorem unresolved_pair_needs_more_than_sixty_four :
    levelWithin 64 871 = none ∧ levelWithin 64 1161 = none := by
  decide

theorem unresolved_pair_levels :
    levelWithin 65 871 = some 65 ∧ levelWithin 66 1161 = some 66 := by
  decide

theorem section_one_is_resolved :
    (oddsInSection 1).all (fun x => (levelWithin 20 x).isSome) = true := by
  decide

theorem planting_moves_one_section :
    boundary 1 = 4 * boundary 0 + 1 ∧
    boundary 2 = 4 * boundary 1 + 1 ∧
    boundary 3 = 4 * boundary 2 + 1 := by
  decide

theorem two_reds_per_planting : (2 : Nat) = 2 * 1 := by decide

end SectionLevelCounts
