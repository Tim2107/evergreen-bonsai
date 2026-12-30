import CrestSpacingRules

/-!
# MatchingPathGaps

Two paths that take the same moves in the same order keep a scaled gap.
A short shoot, a long shoot and a planting are written as equations on Nat.
-/

namespace LeanStructural

inductive PathMove
  | shortShoot
  | longShoot
  | planting
  deriving DecidableEq, Repr

/-- One legal move from x to z. -/
def MoveStep : PathMove → Nat → Nat → Prop
  | .shortShoot, x, z => 3 * z + 1 = 2 * x
  | .longShoot, x, z => 3 * z + 1 = 4 * x
  | .planting, x, z => z = 4 * x + 1

def shootWeight : PathMove → Nat
  | .planting => 0
  | _ => 1

def doublingWeight : PathMove → Nat
  | .shortShoot => 1
  | .longShoot => 2
  | .planting => 2

def shootTotal : List PathMove → Nat
  | [] => 0
  | m :: rest => shootWeight m + shootTotal rest

def doublingTotal : List PathMove → Nat
  | [] => 0
  | m :: rest => doublingWeight m + doublingTotal rest

/-- Both paths follow the same list of moves. -/
inductive SameMoves : List PathMove → Nat → Nat → Nat → Nat → Prop
  | nil (x y : Nat) : SameMoves [] x y x y
  | cons {m : PathMove} {rest : List PathMove} {x y x1 y1 x' y' : Nat} :
      MoveStep m x x1 → MoveStep m y y1 →
      SameMoves rest x1 y1 x' y' →
      SameMoves (m :: rest) x y x' y'

/-- A single shared move multiplies the gap by its doubling factor and,
    for a shoot, divides it by three. -/
theorem move_gap {m : PathMove} {x y x' y' : Nat} (hle : x ≤ y)
    (hx : MoveStep m x x') (hy : MoveStep m y y') :
    x' ≤ y' ∧ 3 ^ shootWeight m * (y' - x') = 2 ^ doublingWeight m * (y - x) := by
  cases m with
  | shortShoot =>
    simp only [MoveStep] at hx hy
    simp only [shootWeight, doublingWeight, Nat.pow_one]
    have hxy : x' ≤ y' := by omega
    refine ⟨hxy, ?_⟩
    have h1 : 3 * y' + 1 = 2 * y := hy
    have h2 : 3 * x' + 1 = 2 * x := hx
    have : 3 * (y' - x') = 2 * (y - x) := by omega
    simpa using this
  | longShoot =>
    simp only [MoveStep] at hx hy
    simp only [shootWeight, doublingWeight]
    have hxy : x' ≤ y' := by omega
    refine ⟨hxy, ?_⟩
    have : 3 * (y' - x') = 4 * (y - x) := by omega
    simpa using this
  | planting =>
    simp only [MoveStep] at hx hy
    simp only [shootWeight, doublingWeight, Nat.pow_zero, Nat.one_mul]
    have hxy : x' ≤ y' := by omega
    refine ⟨hxy, ?_⟩
    omega

/-- **The gap survives every shared move, including plantings.** -/
theorem sameMoves_gap {moves : List PathMove} {x y x' y' : Nat}
    (hle : x ≤ y) (h : SameMoves moves x y x' y') :
    x' ≤ y' ∧
    3 ^ shootTotal moves * (y' - x') = 2 ^ doublingTotal moves * (y - x) := by
  induction h with
  | nil x y =>
    simp [shootTotal, doublingTotal]
    exact hle
  | cons hx hy hrest ih =>
    rename_i m rest x y x1 y1 x' y'
    obtain ⟨h1, g1⟩ := move_gap hle hx hy
    obtain ⟨h2, g2⟩ := ih h1
    refine ⟨h2, ?_⟩
    simp only [shootTotal, doublingTotal, Nat.pow_add]
    calc
      3 ^ shootWeight m * 3 ^ shootTotal rest * (y' - x')
          = 3 ^ shootWeight m * (3 ^ shootTotal rest * (y' - x')) := by ac_rfl
      _ = 3 ^ shootWeight m * (2 ^ doublingTotal rest * (y1 - x1)) := by rw [g2]
      _ = 2 ^ doublingTotal rest * (3 ^ shootWeight m * (y1 - x1)) := by ac_rfl
      _ = 2 ^ doublingTotal rest * (2 ^ doublingWeight m * (y - x)) := by rw [g1]
      _ = 2 ^ doublingWeight m * 2 ^ doublingTotal rest * (y - x) := by ac_rfl

/-- The larger path stays larger, so it cannot contain a smaller node later
    along the shared stretch. -/
theorem sameMoves_preserves_order {moves : List PathMove} {x y x' y' : Nat}
    (hlt : x < y) (h : SameMoves moves x y x' y') : x' < y' := by
  obtain ⟨hle, gap⟩ := sameMoves_gap (Nat.le_of_lt hlt) h
  have hpos : 0 < y - x := by omega
  have hpow : 0 < 2 ^ doublingTotal moves := Nat.pow_pos (by decide)
  have : 0 < 3 ^ shootTotal moves * (y' - x') := by
    rw [gap]
    exact Nat.mul_pos hpow hpos
  have : 0 < y' - x' := Nat.pos_of_mul_pos_left this
  omega

theorem three_pow_odd_gap (n : Nat) : 3 ^ n % 2 = 1 := three_pow_odd n

/-- If both inputs are odd, the input gap is even and divisible by 3^s,
    and the output gap is divisible by 2^(D+1). -/
theorem sameMoves_gap_divisibility {moves : List PathMove} {x y x' y' : Nat}
    (hle : x ≤ y) (hxodd : x % 2 = 1) (hyodd : y % 2 = 1)
    (h : SameMoves moves x y x' y') :
    2 ∣ y - x ∧ 3 ^ shootTotal moves ∣ y - x ∧
      2 ^ (doublingTotal moves + 1) ∣ y' - x' := by
  obtain ⟨_, gap⟩ := sameMoves_gap hle h
  have heven : 2 ∣ y - x := ⟨(y - x) / 2, by omega⟩
  have hthree : 3 ^ shootTotal moves ∣ y - x := by
    have hdvd : 3 ^ shootTotal moves ∣ 2 ^ doublingTotal moves * (y - x) := ⟨y' - x', gap.symm⟩
    have hcop : Nat.Coprime (3 ^ shootTotal moves) (2 ^ doublingTotal moves) :=
      Nat.Coprime.pow _ _ (by decide : Nat.Coprime 3 2)
    exact Nat.Coprime.dvd_of_dvd_mul_left hcop hdvd
  have hpow : 2 ^ (doublingTotal moves + 1) ∣ 3 ^ shootTotal moves * (y' - x') := by
    rw [gap, Nat.pow_succ]
    obtain ⟨c, hc⟩ := heven
    refine ⟨c, ?_⟩
    rw [hc]
    ac_rfl
  have hout : 2 ^ (doublingTotal moves + 1) ∣ y' - x' :=
    two_pow_dvd_of_odd_mul (three_pow_odd _) hpow
  exact ⟨heven, hthree, hout⟩

/-- The worked pair of seeds 85 and 733, following green, red, planting, green, red. -/
theorem path_example_85_733 :
    3 * 113 + 1 = 4 * 85 ∧ 3 * 75 + 1 = 2 * 113 ∧ 301 = 4 * 75 + 1 ∧
    3 * 401 + 1 = 4 * 301 ∧ 3 * 267 + 1 = 2 * 401 ∧
    3 * 977 + 1 = 4 * 733 ∧ 3 * 651 + 1 = 2 * 977 ∧ 2605 = 4 * 651 + 1 ∧
    3 * 3473 + 1 = 4 * 2605 ∧ 3 * 2315 + 1 = 2 * 3473 ∧
    733 - 85 = 2 ^ 3 * 3 ^ 4 ∧ 977 - 113 = 2 ^ 5 * 3 ^ 3 ∧
    651 - 75 = 2 ^ 6 * 3 ^ 2 ∧ 2605 - 301 = 2 ^ 8 * 3 ^ 2 ∧
    3473 - 401 = 2 ^ 10 * 3 ∧ 2315 - 267 = 2 ^ 11 := by
  decide

/-- Planting adds two factors of two and keeps the factors of three. -/
theorem path_example_planting_gap :
    2605 - 301 = 4 * (651 - 75) ∧ (651 - 75) % 9 = 0 ∧ (2605 - 301) % 9 = 0 := by
  decide

end LeanStructural
