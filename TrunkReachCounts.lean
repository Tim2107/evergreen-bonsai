set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

/-
  Trunk reaches: arrivals from the next reach, the two-red example,
  and the counts forced by one missing member.
-/

namespace TrunkReachCounts

def boundary (k : Nat) : Nat := (4 ^ (k + 1) - 1) / 3

theorem reach_two_bounds : boundary 2 = 21 ∧ boundary 3 = 85 := by decide

def dropTwos : Nat → Nat → Nat
  | 0, v => v
  | fuel + 1, v => if v % 2 = 0 then dropTwos fuel (v / 2) else v

def parent (x : Nat) : Nat := dropTwos (3 * x + 1) (3 * x + 1)

def levelWithin : Nat → Nat → Option Nat
  | 0, x => if x = 1 then some 0 else none
  | fuel + 1, x =>
    if x = 1 then some 0
    else
      match levelWithin fuel (parent x) with
      | none => none
      | some d => some (d + 1)

theorem arrival_parents :
    parent 59 = 89 ∧ parent 63 = 95 ∧ parent 67 = 101 ∧ parent 71 = 107 ∧
    parent 75 = 113 ∧ parent 79 = 119 ∧ parent 83 = 125 := by
  decide

theorem arrival_levels :
    levelWithin 50 59 = some 10 ∧ levelWithin 50 63 = some 39 ∧
    levelWithin 50 67 = some 8 ∧ levelWithin 50 71 = some 37 ∧
    levelWithin 50 75 = some 3 ∧ levelWithin 50 79 = some 11 ∧
    levelWithin 50 83 = some 40 := by
  decide

theorem arrival_parents_are_red :
    89 % 3 = 2 ∧ 95 % 3 = 2 ∧ 101 % 3 = 2 ∧ 107 % 3 = 2 ∧
    113 % 3 = 2 ∧ 119 % 3 = 2 ∧ 125 % 3 = 2 := by
  decide

theorem two_red_example :
    (2 * 2141 - 1) / 3 = 1427 ∧ (2 * 1427 - 1) / 3 = 951 := by
  decide

theorem two_red_example_vine : 951 % 3 = 0 := by decide

theorem attained_level_count : 49 - 6 = 43 := by decide

theorem checked_starting_odds : (boundary 8 - 3) / 2 = 43689 := by decide

theorem forced_counts :
    3 ^ 0 = 1 ∧ 3 ^ 1 = 3 ∧ 3 ^ 2 = 9 ∧ 3 ^ 5 = 243 ∧
    3 ^ 10 = 59049 ∧ 3 ^ 20 = 3486784401 := by
  decide

theorem reach_distances :
    83 + 3 * 0 = 83 ∧ 83 + 3 * 1 = 86 ∧ 83 + 3 * 2 = 89 ∧
    83 + 3 * 5 = 98 ∧ 83 + 3 * 10 = 113 ∧ 83 + 3 * 20 = 143 := by
  decide

theorem ten_repetitions : 3 * 10 = 30 ∧ 2 + 30 = 32 ∧ 32 + 83 = 115 := by
  decide

theorem chosen_reach_slots : (27 : Nat) = 3 ^ 3 := by decide

theorem shift_table :
    803 = 803 ∧ 51413 = 64 * 803 + 21 ∧ 3290453 = 64 * 51413 + 21 := by
  decide

theorem shift_children :
    (2 * 803 - 1) / 3 = 535 ∧
    (2 * 51413 - 1) / 3 = 34275 ∧
    (2 * 3290453 - 1) / 3 = 2193635 := by
  decide

theorem counterpart_step : 64 * 59 + 35 = 3811 := by decide

theorem span_bound : 4 + 26 = 30 := by decide

end TrunkReachCounts
