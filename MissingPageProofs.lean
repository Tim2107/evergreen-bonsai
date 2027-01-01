set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

/-
  Newly read pages: vine-tripling routes, green-tripling identities,
  prescribed neighbour sides, section certificates, and trunk arrivals.
-/

namespace MissingPageProofs

structure Affine where
  slope : Nat
  const : Nat
deriving DecidableEq, Repr

def plant (f : Affine) : Affine := ⟨4 * f.slope, 4 * f.const + 1⟩

def undoPlant (f : Affine) : Option Affine :=
  if f.slope % 4 = 0 ∧ (f.const - 1) % 4 = 0 ∧ 1 ≤ f.const then
    some ⟨f.slope / 4, (f.const - 1) / 4⟩
  else none

def red (f : Affine) : Option Affine :=
  if f.slope % 3 = 0 ∧ f.const % 3 = 2 then
    some ⟨2 * f.slope / 3, (2 * f.const - 1) / 3⟩
  else none

def undoRed (f : Affine) : Option Affine :=
  if f.slope % 2 = 0 ∧ (3 * f.const + 1) % 2 = 0 then
    some ⟨3 * f.slope / 2, (3 * f.const + 1) / 2⟩
  else none

def green (f : Affine) : Option Affine :=
  if f.slope % 3 = 0 ∧ f.const % 3 = 1 then
    some ⟨4 * f.slope / 3, (4 * f.const - 1) / 3⟩
  else none

def undoGreen (f : Affine) : Option Affine :=
  if f.slope % 4 = 0 ∧ (3 * f.const + 1) % 4 = 0 then
    some ⟨3 * f.slope / 4, (3 * f.const + 1) / 4⟩
  else none

def tripleVine (f : Affine) : Option Affine :=
  if f.slope % 3 = 0 ∧ f.const % 3 = 0 then
    some ⟨3 * f.slope, 3 * f.const⟩
  else none

def step (f : Affine) : Char → Option Affine
  | 'P' => some (plant f)
  | 'p' => undoPlant f
  | 'R' => red f
  | 'r' => undoRed f
  | 'G' => green f
  | 'g' => undoGreen f
  | 'D' => tripleVine f
  | _ => none

def run (f : Affine) : List Char → Option Affine
  | [] => some f
  | c :: cs =>
    match step f c with
    | none => none
    | some g => run g cs

def countD (word : List Char) : Nat :=
  word.foldl (fun n c => if c = 'D' then n + 1 else n) 0

theorem vine_row_one :
    run ⟨8, 7⟩ ['r'] = some ⟨12, 11⟩ := by decide

theorem vine_row_three :
    run ⟨12, 1⟩ ['P','P','D','D','p','R','G','P','D','D','p','r','p','G','R','D','g','p','p','R','R','P','R','P','P','D','D','p','r','r','p','G','R','R','D','p','p','G','D','D','D','r','p','G','G','R','R','R','D','p','r','p','p','p','R'] = some ⟨36, 3⟩ := by
  decide

theorem vine_row_seven :
    run ⟨24, 5⟩ ['P','D','D','D','D','p','R','G','R','P','D','D','p','p','p','p','R','R','D','p','R'] = some ⟨36, 7⟩ := by
  decide

theorem vine_row_fifteen :
    run ⟨12, 5⟩ ['P','D','D','p','R','G','P','D','D','p','r','p','G','R','D','D','r','p','G','G','R','R','D','p','p','p'] = some ⟨36, 15⟩ := by
  decide

theorem vine_row_nineteen :
    run ⟨24, 13⟩ ['P','P','D','D','p','R','G','P','D','D','p','r','p','G','R','D','g','p','p','R','P','D','D','p','R','G','R','P','D','D','p','p','p','p','R','R','D','p','R'] = some ⟨36, 19⟩ := by
  decide

theorem vine_row_twenty_seven :
    run ⟨12, 9⟩ ['D'] = some ⟨36, 27⟩ := by decide

theorem vine_row_thirty_one :
    run ⟨32, 27⟩ ['r', 'g'] = some ⟨36, 31⟩ := by decide

theorem vine_tripling_uses :
    countD ['r'] +
    countD ['P','P','D','D','p','R','G','P','D','D','p','r','p','G','R','D','g','p','p','R','R','P','R','P','P','D','D','p','r','r','p','G','R','R','D','p','p','G','D','D','D','r','p','G','G','R','R','R','D','p','r','p','p','p','R'] +
    countD ['P','D','D','D','D','p','R','G','R','P','D','D','p','p','p','p','R','R','D','p','R'] +
    countD ['P','D','D','p','R','G','P','D','D','p','r','p','G','R','D','D','r','p','G','G','R','R','D','p','p','p'] +
    countD ['P','P','D','D','p','R','G','P','D','D','p','r','p','G','R','D','g','p','p','R','P','D','D','p','R','G','R','P','D','D','p','p','p','p','R','R','D','p','R'] +
    countD ['D'] +
    countD ['r', 'g'] = 37 := by
  decide

theorem vine_route_operations :
    (1 + 55 + 21 + 26 + 39 + 1 + 2 : Nat) = 145 := by decide

theorem vine_rows_start_earlier (j : Nat) :
    8 * j + 7 < 12 * j + 11 ∧
    12 * j + 1 < 36 * j + 3 ∧
    24 * j + 5 < 36 * j + 7 ∧
    12 * j + 5 < 36 * j + 15 ∧
    24 * j + 13 < 36 * j + 19 ∧
    12 * j + 9 < 36 * j + 27 ∧
    32 * j + 27 < 36 * j + 31 := by
  omega

theorem vine_residue_partition :
    (12 * 0 + 11) % 36 = 11 ∧ (12 * 1 + 11) % 36 = 23 ∧ (12 * 2 + 11) % 36 = 35 ∧
    (36 * 0 + 3) % 36 = 3 ∧ (36 * 0 + 7) % 36 = 7 ∧ (36 * 0 + 15) % 36 = 15 ∧
    (36 * 0 + 19) % 36 = 19 ∧ (36 * 0 + 27) % 36 = 27 ∧ (36 * 0 + 31) % 36 = 31 := by
  decide

/- Page 6: green tripling implies vine tripling. -/

theorem green_chain_first (v : Nat) :
    4 * v + 1 = 4 * v + 1 ∧
    4 * (4 * v + 1) - 1 = 16 * v + 3 ∧
    3 * (16 * v + 3) + 1 = 2 * (24 * v + 5) ∧
    (24 * v + 5) - 1 = 4 * (6 * v + 1) := by
  omega

theorem green_chain_second (v : Nat) :
    4 * (6 * v + 1) - 1 = 3 * (8 * v + 1) ∧
    4 * (8 * v + 1) - 1 = 32 * v + 3 ∧
    3 * (32 * v + 3) + 1 = 2 * (48 * v + 5) ∧
    (48 * v + 5) - 1 = 4 * (12 * v + 1) ∧
    (12 * v + 1) - 1 = 4 * (3 * v) := by
  omega

theorem green_sources_are_one_mod_three (v : Nat) (hv : v % 3 = 0) :
    (4 * v + 1) % 3 = 1 ∧ (8 * v + 1) % 3 = 1 := by
  omega

theorem left_neighbour_is_triple (x : Nat) (hx : x % 3 = 1) :
    3 * ((4 * x - 1) / 3) = 4 * x - 1 := by
  omega

/- Prescribed side of a planted seed, by the seed's remainder modulo three. -/

theorem planted_seed_neighbours_are_red_slots (x : Nat) :
    (4 * x + 1) - 2 = 4 * x - 1 ∧ (4 * x + 1) + 2 = 4 * x + 3 := by
  omega

theorem prescribed_left_when_seed_two (x : Nat) (hx : (4 * x + 1) % 3 = 2) :
    (4 * x - 1) % 3 = 0 := by
  omega

theorem prescribed_right_when_seed_one (x : Nat) (hx : (4 * x + 1) % 3 = 1) :
    (4 * x + 3) % 3 = 0 := by
  omega

theorem blind_seed_neighbours_are_not_vines (x : Nat) (hx : (4 * x + 1) % 3 = 0) :
    (4 * x - 1) % 3 ≠ 0 ∧ (4 * x + 3) % 3 ≠ 0 := by
  omega

theorem left_neighbour_green_source (x : Nat) (hx : (4 * x + 1) % 3 = 2) :
    x % 3 = 1 := by
  omega

theorem left_neighbour_mod_eight (x : Nat) (hx : x % 2 = 1) :
    (4 * x - 1) % 8 = 3 := by
  omega

/- Two-red family. -/

theorem two_red_family (j : Nat) :
    4 * (49 + 54 * j) + 1 = 197 + 216 * j ∧
    (16 * (49 + 54 * j) - 1) / 9 = 87 + 96 * j ∧
    3 * (87 + 96 * j) = 261 + 288 * j := by
  omega

theorem two_red_example_family : 49 + 54 * 9 = 535 ∧ 87 + 96 * 9 = 951 := by
  decide

/- Section certificate arithmetic. -/

theorem section_certificate_bound (u v : Nat) (h : 3 * u ≤ v) (hv : v < 3) : u = 0 := by
  omega

theorem section_certificate_iterate (u t : Nat) (h : 3 ^ t * u < 3 ^ t) : u = 0 := by
  cases u with
  | zero => rfl
  | succ u =>
    have hp : 1 ≤ 3 ^ t := Nat.one_le_pow _ _ (by decide)
    have : 3 ^ t * 1 ≤ 3 ^ t * (u + 1) := Nat.mul_le_mul_left _ (by omega)
    omega

theorem level_two_formula_step (k : Nat) :
    1 + 2 * ((k + 3) / 3) = (1 + 2 * (k / 3)) + 2 := by
  omega

theorem level_three_constant : 2 ^ 2 * 9 ^ 1 = 36 := by decide

theorem level_four_constant : 2 ^ 3 * 27 ^ 2 = 5832 := by decide

theorem level_three_example : 18 * 1000000 * 1000000 + 5 * 1000000 = 18000005000000 := by
  decide

theorem unresolved_certificate : 2 < 3 := by decide

/- Trunk arrivals. -/

def boundary (k : Nat) : Nat := (4 ^ (k + 1) - 1) / 3

theorem trunk_reach_two : boundary 2 = 21 ∧ boundary 3 = 85 := by decide

theorem arrival_count_examples :
    (boundary 0 + 2) / 3 = 1 ∧
    (boundary 1 + 2) / 3 = 2 ∧
    (boundary 2 + 2) / 3 = 7 ∧
    (boundary 3 + 2) / 3 = 29 := by
  decide

theorem family_shift (p y : Nat) (hp : 1 ≤ p) (h : 2 * p - 1 = 3 * y) :
    2 * (64 * p + 21) - 1 = 3 * (64 * y + 35) := by
  omega

theorem chosen_reach_gap : 2 + 81 * 2 = 164 ∧ 3 * 10 + 83 = 113 ∧ 3 ^ 10 = 59049 := by
  decide

theorem preparation_example :
    4 * 75 + 1 = 301 ∧ 4 * 301 + 1 = 1205 ∧
    (2 * 1205 - 1) / 3 = 803 ∧ (2 * 803 - 1) / 3 = 535 := by
  decide

end MissingPageProofs
