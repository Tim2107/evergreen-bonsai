import PedigreeRows

/-!
# PedigreeHorizon

An earlier limb's unused shoots can rule out a later limb across several
plantings. The three profiles G2 R1 G1, R2 and G2 fit in every neighbouring
pair, but cannot occur as three consecutive limbs.
-/

namespace LeanStructural
namespace Horizon

/-- A path of shoots, written with cleared denominators. -/
inductive Path : LimbWord → Nat → Nat → Prop where
  | stop (node : Nat) : Path [] node node
  | short {rest : LimbWord} {node next finish : Nat} :
      3 * next + 1 = 2 * node → Path rest next finish →
      Path (SegmentStep.shortStep :: rest) node finish
  | long {rest : LimbWord} {node next finish : Nat} :
      3 * next + 1 = 4 * node → Path rest next finish →
      Path (SegmentStep.longStep :: rest) node finish

abbrev red : SegmentStep := SegmentStep.shortStep
abbrev green : SegmentStep := SegmentStep.longStep

/-- A complete limb profile ending at a vine. -/
def Full (profile : LimbWord) (seed : Nat) : Prop :=
  seed % 8 = 5 ∧ ∃ finish, Path profile seed finish ∧ finish % 3 = 0

/-- The bearer reached after a given number of shoots. -/
def BearerAt (profile : LimbWord) (seed position bearer : Nat) : Prop :=
  position ≤ profile.length ∧ Path (profile.take position) seed bearer

/-- One limb plants the next at some bearer. -/
def Plants (before after : LimbWord) (seed next : Nat) : Prop :=
  Full before seed ∧ Full after next ∧
    ∃ position bearer, BearerAt before seed position bearer ∧ next = 4 * bearer + 1

def firstProfile : LimbWord := [green, green, red, green]
def middleProfile : LimbWord := [red, red]
def thirdProfile : LimbWord := [green, green]

theorem horizon_path_unique {profile : LimbWord} {start firstFinish secondFinish : Nat}
    (hfirst : Path profile start firstFinish) (hsecond : Path profile start secondFinish) :
    firstFinish = secondFinish := by
  induction hfirst with
  | stop node =>
      cases hsecond
      rfl
  | short hstep rest ih =>
      cases hsecond with
      | short hstep2 rest2 =>
          have heq : _ := (show ∀ (a b c : Nat), 3 * a + 1 = 2 * c → 3 * b + 1 = 2 * c → a = b by
            intro a b c ha hb; omega) _ _ _ hstep hstep2
          subst heq
          exact ih rest2
  | long hstep rest ih =>
      cases hsecond with
      | long hstep2 rest2 =>
          have heq : _ := (show ∀ (a b c : Nat), 3 * a + 1 = 4 * c → 3 * b + 1 = 4 * c → a = b by
            intro a b c ha hb; omega) _ _ _ hstep hstep2
          subst heq
          exact ih rest2

/-- The first short shoot after planting is parallel to the first long shoot of the bearer. -/
theorem horizon_first_short_parallel {bearer original planted : Nat}
    (horiginal : 3 * original + 1 = 4 * bearer)
    (hplanted : 3 * planted + 1 = 2 * (4 * bearer + 1)) :
    planted = 2 * original + 1 := by omega

/-- Short shoots preserve the relation between an original node and twice that node plus one. -/
theorem horizon_short_preserves_parallel {original nextOriginal nextPlanted : Nat}
    (horiginal : 3 * nextOriginal + 1 = 2 * original)
    (hplanted : 3 * nextPlanted + 1 = 2 * (2 * original + 1)) :
    nextPlanted = 2 * nextOriginal + 1 := by omega

theorem horizon_parallel_residues (original : Nat) :
    ((2 * original + 1) % 3 = 2 ↔ original % 3 = 2) ∧
    ((2 * original + 1) % 3 = 1 ↔ original % 3 = 0) ∧
    ((2 * original + 1) % 3 = 0 ↔ original % 3 = 1) := by omega

/-- Repeated short shoots. -/
inductive ShortRun : Nat → Nat → Nat → Prop where
  | zero (node : Nat) : ShortRun 0 node node
  | succ {count start next finish : Nat} :
      3 * next + 1 = 2 * start → ShortRun count next finish →
      ShortRun (count + 1) start finish

theorem horizon_run_parallel {count original originalEnd : Nat}
    (horiginal : ShortRun count original originalEnd) :
    ∀ planted plantedEnd, planted = 2 * original + 1 →
      ShortRun count planted plantedEnd → plantedEnd = 2 * originalEnd + 1 := by
  induction horiginal with
  | zero node =>
      intro planted plantedEnd hrel hplanted
      cases hplanted
      exact hrel
  | succ hstep rest ih =>
      intro planted plantedEnd hrel hplanted
      cases hplanted with
      | succ hstep2 rest2 =>
          subst hrel
          exact ih _ _ (horizon_short_preserves_parallel hstep hstep2) rest2

/-- The planted node has a parallel short shoot whenever the original node does, and conversely. -/
theorem horizon_parallel_short_existence (original : Nat) :
    (original % 3 = 2 →
      ∃ nextOriginal nextPlanted,
        3 * nextOriginal + 1 = 2 * original ∧
        3 * nextPlanted + 1 = 2 * (2 * original + 1) ∧
        nextPlanted = 2 * nextOriginal + 1) := by
  intro h
  refine ⟨(2 * original - 1) / 3, (2 * (2 * original + 1) - 1) / 3, ?_⟩
  omega

theorem horizon_plant_final_long {original originalEnd last : Nat}
    (horiginal : 3 * originalEnd + 1 = 4 * original)
    (hlast : 3 * last + 1 = 4 * (4 * (2 * original + 1) + 1)) :
    last = 8 * originalEnd + 9 := by omega

theorem horizon_final_correspondence (originalEnd : Nat) :
    ((8 * originalEnd + 9) % 3 = 0 ↔ originalEnd % 3 = 0) ∧
    ((8 * originalEnd + 9) % 3 = 2 ↔ originalEnd % 3 = 1) ∧
    ((8 * originalEnd + 9) % 3 = 1 ↔ originalEnd % 3 = 2) := by omega

/-- Generalized three-limb exclusion. The first bearer takes one long shoot,
then any number of short shoots, then a final long shoot to a vine.
The planted middle limb takes one more short shoot than that short run. -/
theorem horizon_general_three_limbs {count bearer firstGreen originalEnd middleStart
    middleEnd thirdEnd : Nat}
    (hfirst : 3 * firstGreen + 1 = 4 * bearer)
    (hshort : ShortRun count firstGreen originalEnd)
    (hlastOriginal : ∃ vine, 3 * vine + 1 = 4 * originalEnd ∧ vine % 3 = 0)
    (hmiddleFirst : 3 * middleStart + 1 = 2 * (4 * bearer + 1))
    (hmiddleRest : ShortRun count middleStart middleEnd)
    (hthird : 3 * thirdEnd + 1 = 4 * (4 * middleEnd + 1)) :
    thirdEnd % 3 = 0 := by
  have hparallel := horizon_first_short_parallel hfirst hmiddleFirst
  have hend := horizon_run_parallel hshort _ _ hparallel hmiddleRest
  rcases hlastOriginal with ⟨vine, hvine, hmod⟩
  subst hend
  have h := horizon_plant_final_long hvine hthird
  omega

theorem horizon_path_nil {start finish : Nat} :
    Path [] start finish ↔ start = finish := by
  constructor
  · intro h; cases h; rfl
  · intro h; subst h; exact Path.stop _

theorem horizon_path_short {rest : LimbWord} {start finish : Nat} :
    Path (red :: rest) start finish ↔
      ∃ next, 3 * next + 1 = 2 * start ∧ Path rest next finish := by
  constructor
  · intro h; cases h with | short hs hp => exact ⟨_, hs, hp⟩
  · intro h; rcases h with ⟨next, hs, hp⟩; exact Path.short hs hp

theorem horizon_path_long {rest : LimbWord} {start finish : Nat} :
    Path (green :: rest) start finish ↔
      ∃ next, 3 * next + 1 = 4 * start ∧ Path rest next finish := by
  constructor
  · intro h; cases h with | long hs hp => exact ⟨_, hs, hp⟩
  · intro h; rcases h with ⟨next, hs, hp⟩; exact Path.long hs hp

/-- Extract the bearer equations after zero to four shoots of the first profile. -/
theorem horizon_first_bearer_equations {seed bearer position : Nat}
    (h : BearerAt firstProfile seed position bearer) :
    (position = 0 ∧ bearer = seed) ∨
    (position = 1 ∧ 3 * bearer + 1 = 4 * seed) ∨
    (position = 2 ∧ ∃ a, 3 * a + 1 = 4 * seed ∧ 3 * bearer + 1 = 4 * a) ∨
    (position = 3 ∧ ∃ a b, 3 * a + 1 = 4 * seed ∧ 3 * b + 1 = 4 * a ∧
      3 * bearer + 1 = 2 * b) ∨
    (position = 4 ∧ ∃ a b c, 3 * a + 1 = 4 * seed ∧ 3 * b + 1 = 4 * a ∧
      3 * c + 1 = 2 * b ∧ 3 * bearer + 1 = 4 * c) := by
  rcases h with ⟨hpos, h⟩
  change position ≤ 4 at hpos
  have hcases : position = 0 ∨ position = 1 ∨ position = 2 ∨ position = 3 ∨ position = 4 := by omega
  rcases hcases with hp | hp | hp | hp | hp <;> subst position
  · change Path [] seed bearer at h
    rw [horizon_path_nil] at h
    exact Or.inl ⟨rfl, h.symm⟩
  · change Path [green] seed bearer at h
    rw [horizon_path_long] at h
    rcases h with ⟨a, ha, h⟩
    rw [horizon_path_nil] at h
    subst a
    exact Or.inr (Or.inl ⟨rfl, ha⟩)
  · change Path [green, green] seed bearer at h
    rw [horizon_path_long] at h
    rcases h with ⟨a, ha, h⟩
    rw [horizon_path_long] at h
    rcases h with ⟨b, hb, h⟩
    rw [horizon_path_nil] at h
    subst b
    exact Or.inr (Or.inr (Or.inl ⟨rfl, a, ha, hb⟩))
  · change Path [green, green, red] seed bearer at h
    rw [horizon_path_long] at h
    rcases h with ⟨a, ha, h⟩
    rw [horizon_path_long] at h
    rcases h with ⟨b, hb, h⟩
    rw [horizon_path_short] at h
    rcases h with ⟨c, hc, h⟩
    rw [horizon_path_nil] at h
    subst c
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, a, b, ha, hb, hc⟩)))
  · change Path [green, green, red, green] seed bearer at h
    rw [horizon_path_long] at h
    rcases h with ⟨a, ha, h⟩
    rw [horizon_path_long] at h
    rcases h with ⟨b, hb, h⟩
    rw [horizon_path_short] at h
    rcases h with ⟨c, hc, h⟩
    rw [horizon_path_long] at h
    rcases h with ⟨d, hd, h⟩
    rw [horizon_path_nil] at h
    subst d
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, a, b, c, ha, hb, hc, hd⟩)))

theorem horizon_first_equations {seed : Nat} (h : Full firstProfile seed) :
    ∃ a b c d, 3 * a + 1 = 4 * seed ∧ 3 * b + 1 = 4 * a ∧
      3 * c + 1 = 2 * b ∧ 3 * d + 1 = 4 * c ∧ d % 3 = 0 := by
  rcases h with ⟨_, finish, h, hend⟩
  change Path [green, green, red, green] seed finish at h
  rw [horizon_path_long] at h
  rcases h with ⟨a, ha, h⟩
  rw [horizon_path_long] at h
  rcases h with ⟨b, hb, h⟩
  rw [horizon_path_short] at h
  rcases h with ⟨c, hc, h⟩
  rw [horizon_path_long] at h
  rcases h with ⟨d, hd, h⟩
  rw [horizon_path_nil] at h
  subst d
  exact ⟨a, b, c, finish, ha, hb, hc, hd, hend⟩

theorem horizon_middle_equations {next : Nat} (h : Full middleProfile next) :
    ∃ a b, 3 * a + 1 = 2 * next ∧ 3 * b + 1 = 2 * a ∧ b % 3 = 0 := by
  rcases h with ⟨_, finish, h, hend⟩
  change Path [red, red] next finish at h
  rw [horizon_path_short] at h
  rcases h with ⟨a, ha, h⟩
  rw [horizon_path_short] at h
  rcases h with ⟨b, hb, h⟩
  rw [horizon_path_nil] at h
  subst b
  exact ⟨a, finish, ha, hb, hend⟩

/-- The planted seed has the colour determined by the bearer's outgoing shoot. -/
theorem horizon_plant_residue (bearer : Nat) :
    ((4 * bearer + 1) % 3 = 1 ↔ bearer % 3 = 0) ∧
    ((4 * bearer + 1) % 3 = 2 ↔ bearer % 3 = 1) ∧
    ((4 * bearer + 1) % 3 = 0 ↔ bearer % 3 = 2) := by omega

theorem horizon_two_reds_bearer {bearer x y : Nat}
    (hx : 3 * x + 1 = 2 * (4 * bearer + 1))
    (hy : 3 * y + 1 = 2 * x) (hyv : y % 3 = 0) :
    bearer % 3 = 1 ∧
      ∃ a b, 3 * a + 1 = 4 * bearer ∧ 3 * b + 1 = 2 * a ∧ b % 3 = 1 := by
  have hbearer : bearer % 3 = 1 := by omega
  refine ⟨hbearer, (4 * bearer - 1) / 3, (y - 1) / 2, ?_⟩
  omega

theorem horizon_cancel_three {left right : Nat} (h : 3 * left = 3 * right) :
    left = right := by omega

theorem horizon_exclude_zero {seed bearer a b x y : Nat}
    (h1 : 3 * a + 1 = 4 * seed) (h2 : 3 * b + 1 = 4 * a)
    (hb : bearer = seed)
    (hx : 3 * x + 1 = 2 * (4 * bearer + 1))
    (hy : 3 * y + 1 = 2 * x) : False := by
  subst bearer
  have ex : x = 2 * a + 1 := by omega
  have ey : y = 2 * b + 1 := by omega
  omega
theorem horizon_exclude_two {b c bearer : Nat}
    (h3 : 3 * c + 1 = 2 * b) (hb : bearer = b)
    (hlong : bearer % 3 = 1) : False := by
  subst bearer
  omega

theorem horizon_exclude_three {c d bearer x y : Nat}
    (h4 : 3 * d + 1 = 4 * c) (h5 : d % 3 = 0) (hb : bearer = c)
    (hx : 3 * x + 1 = 2 * (4 * bearer + 1))
    (hy : 3 * y + 1 = 2 * x) : False := by
  subst bearer
  have ex : x = 2 * d + 1 := by omega
  omega

theorem horizon_exclude_four {d bearer : Nat}
    (h5 : d % 3 = 0) (hb : bearer = d)
    (hlong : bearer % 3 = 1) : False := by omega

theorem horizon_same_long {node left right : Nat}
    (hleft : 3 * left + 1 = 4 * node) (hright : 3 * right + 1 = 4 * node) :
    left = right :=
  Eq.symm (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    (Nat.add_right_cancel (hright.trans hleft.symm)))

theorem horizon_same_short {node left right : Nat}
    (hleft : 3 * left + 1 = 2 * node) (hright : 3 * right + 1 = 2 * node) :
    left = right :=
  Eq.symm (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    (Nat.add_right_cancel (hright.trans hleft.symm)))

theorem horizon_long_residue {node next : Nat} (h : 3 * next + 1 = 4 * node) :
    node % 3 = 1 := by omega

/-- In the first profile, only the bearer after the first long shoot can plant a full R2 limb. -/
theorem horizon_first_bearer_unique {seed bearer position : Nat}
    (hfirst : Full firstProfile seed)
    (hmiddle : Full middleProfile (4 * bearer + 1))
    (hbearer : BearerAt firstProfile seed position bearer) :
    position = 1 := by
  rcases horizon_first_equations hfirst with ⟨a, b, c, d, h1, h2, h3, h4, h5⟩
  rcases horizon_middle_equations hmiddle with ⟨x, y, hx, hy, hend⟩
  have hlong := (horizon_two_reds_bearer hx hy hend).1
  rcases horizon_first_bearer_equations hbearer with h | h | h | h | h
  · exact False.elim (horizon_exclude_zero h1 h2 h.2 hx hy)
  · exact h.1
  · rcases h with ⟨_, a2, ha2, hb⟩
    have ea : a2 = a := horizon_same_long ha2 h1
    have eb : bearer = b := horizon_same_long (ea ▸ hb) h2
    exact False.elim (horizon_exclude_two h3 eb hlong)
  · rcases h with ⟨_, a2, b2, ha2, hb2, hb⟩
    have ea : a2 = a := horizon_same_long ha2 h1
    have eb : b2 = b := horizon_same_long (ea ▸ hb2) h2
    have ec : bearer = c := horizon_same_short (eb ▸ hb) h3
    exact False.elim (horizon_exclude_three h4 h5 ec hx hy)
  · rcases h with ⟨_, a2, b2, c2, ha2, hb2, hc2, hb⟩
    have ea : a2 = a := horizon_same_long ha2 h1
    have eb : b2 = b := horizon_same_long (ea ▸ hb2) h2
    have ec : c2 = c := horizon_same_short (eb ▸ hc2) h3
    have ed : bearer = d := horizon_same_long (ec ▸ hb) h4
    exact False.elim (horizon_exclude_four h5 ed hlong)

theorem horizon_middle_bearer_unique {middle bearer position : Nat}
    (hmiddle : Full middleProfile middle)
    (hthirdStart : (4 * bearer + 1) % 3 = 1)
    (hbearer : BearerAt middleProfile middle position bearer) :
    position = 2 := by
  rcases horizon_middle_equations hmiddle with ⟨a, b, ha, hb, hend⟩
  have hvin : bearer % 3 = 0 := (horizon_plant_residue bearer).1.mp hthirdStart
  rcases hbearer with ⟨hpos, h⟩
  change position ≤ 2 at hpos
  have hcases : position = 0 ∨ position = 1 ∨ position = 2 := by omega
  rcases hcases with hp | hp | hp <;> subst position
  · change Path [] middle bearer at h
    rw [horizon_path_nil] at h
    omega
  · change Path [red] middle bearer at h
    rw [horizon_path_short] at h
    rcases h with ⟨x, hx, h⟩
    rw [horizon_path_nil] at h
    omega
  · rfl

theorem horizon_final_contradiction {a b c d bearer1 bearer2 x y z zz : Nat}
    (h0 : bearer1 = a)
    (h2 : 3 * b + 1 = 4 * a) (h3 : 3 * c + 1 = 2 * b)
    (h4 : 3 * d + 1 = 4 * c) (h5 : d % 3 = 0)
    (hx : 3 * x + 1 = 2 * (4 * bearer1 + 1))
    (hy : 3 * y + 1 = 2 * x) (he : y = bearer2)
    (hz : 3 * z + 1 = 4 * (4 * bearer2 + 1))
    (hzz : 3 * zz + 1 = 4 * z) : False := by
  subst bearer1 bearer2
  have ex : x = 2 * b + 1 := by omega
  have ey : y = 2 * c + 1 := by omega
  subst x y
  have ez : z = 8 * d + 9 := horizon_plant_final_long h4 hz
  omega

/-- No seed can start three consecutive limbs with these profiles, regardless of bearer positions. -/
theorem horizon_three_limbs_impossible (seed middle third : Nat) :
    ¬ (Plants firstProfile middleProfile seed middle ∧
       Plants middleProfile thirdProfile middle third) := by
  rintro ⟨⟨hfirst, hmiddle, pos1, bearer1, hb1, hp1⟩,
          ⟨_, hthird, pos2, bearer2, hb2, hp2⟩⟩
  subst middle
  subst third
  have e1 := horizon_first_bearer_unique hfirst hmiddle hb1
  subst pos1
  rcases hthird with ⟨_, thirdFinish, hthirdPath, _⟩
  change Path [green, green] (4 * bearer2 + 1) thirdFinish at hthirdPath
  rw [horizon_path_long] at hthirdPath
  rcases hthirdPath with ⟨z, hz, hthirdPath⟩
  rw [horizon_path_long] at hthirdPath
  rcases hthirdPath with ⟨zz, hzz, _⟩
  have e2 : pos2 = 2 := horizon_middle_bearer_unique hmiddle (by omega) hb2
  subst pos2
  rcases hb1 with ⟨_, hb1⟩
  change Path [green] seed bearer1 at hb1
  rw [horizon_path_long] at hb1
  rcases hb1 with ⟨a1, ha1, hnil1⟩
  rw [horizon_path_nil] at hnil1
  rcases hb2 with ⟨_, hb2⟩
  change Path [red, red] (4 * bearer1 + 1) bearer2 at hb2
  rw [horizon_path_short] at hb2
  rcases hb2 with ⟨x2, hx2, hb2⟩
  rw [horizon_path_short] at hb2
  rcases hb2 with ⟨y2, hy2, hb2⟩
  rw [horizon_path_nil] at hb2
  rcases horizon_first_equations hfirst with ⟨a, b, c, d, h1, h2, h3, h4, h5⟩
  have e0 : bearer1 = a := horizon_same_long (hnil1 ▸ ha1) h1
  exact horizon_final_contradiction e0 h2 h3 h4 h5 hx2 hy2 hb2 hz hzz

theorem horizon_not_vine_of_long {node next : Nat}
    (h : 3 * next + 1 = 4 * node) (hv : node % 3 = 0) : False := by omega

theorem horizon_three_positions {position : Nat} (h : position ≤ 2) :
    position = 0 ∨ position = 1 ∨ position = 2 := by omega

theorem horizon_third_bearer_unique {third bearer position : Nat}
    (hthird : Full thirdProfile third)
    (hnext : Full firstProfile (4 * bearer + 1))
    (hbearer : BearerAt thirdProfile third position bearer) :
    position = 2 := by
  rcases hthird with ⟨_, finish, h, hend⟩
  change Path [green, green] third finish at h
  rw [horizon_path_long] at h
  rcases h with ⟨a, ha, h⟩
  rw [horizon_path_long] at h
  rcases h with ⟨b, hb, h⟩
  rw [horizon_path_nil] at h
  rcases horizon_first_equations hnext with ⟨x, y, z, w, hx, _⟩
  have hxres : (4 * bearer + 1) % 3 = 1 := horizon_long_residue hx
  have hvin : bearer % 3 = 0 := (horizon_plant_residue bearer).1.mp hxres
  rcases hbearer with ⟨hpos, hp⟩
  change position ≤ 2 at hpos
  have hcases : position = 0 ∨ position = 1 ∨ position = 2 := horizon_three_positions hpos
  rcases hcases with h0 | h1 | h2 <;> subst position
  · change Path [] third bearer at hp
    rw [horizon_path_nil] at hp
    subst third
    exact False.elim (horizon_not_vine_of_long ha hvin)
  · change Path [green] third bearer at hp
    rw [horizon_path_long] at hp
    rcases hp with ⟨c, hc, hp⟩
    rw [horizon_path_nil] at hp
    have ec : bearer = a := horizon_same_long (hp ▸ hc) ha
    exact False.elim (horizon_not_vine_of_long hb (ec ▸ hvin))
  · rfl
/-- Each neighbouring pair is realizable separately, including the return to the first profile. -/
theorem horizon_pairs_realizable :
    Plants firstProfile middleProfile 37 197 ∧
    Plants middleProfile thirdProfile 1925 3421 ∧
    Plants thirdProfile firstProfile 14221 101125 := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨⟨by decide, 57, ?_, by decide⟩, ⟨by decide, 87, ?_, by decide⟩, 1, 49, ⟨by decide, ?_⟩, by decide⟩
    · exact Path.long (next := 49) (by decide) (Path.long (next := 65) (by decide)
        (Path.short (next := 43) (by decide) (Path.long (next := 57) (by decide) (Path.stop 57))))
    · exact Path.short (next := 131) (by decide) (Path.short (next := 87) (by decide) (Path.stop 87))
    · exact Path.long (next := 49) (by decide) (Path.stop 49)
  · refine ⟨⟨by decide, 855, ?_, by decide⟩, ⟨by decide, 6081, ?_, by decide⟩, 2, 855, ⟨by decide, ?_⟩, by decide⟩
    · exact Path.short (next := 1283) (by decide) (Path.short (next := 855) (by decide) (Path.stop 855))
    · exact Path.long (next := 4561) (by decide) (Path.long (next := 6081) (by decide) (Path.stop 6081))
    · exact Path.short (next := 1283) (by decide) (Path.short (next := 855) (by decide) (Path.stop 855))
  · refine ⟨⟨by decide, 25281, ?_, by decide⟩, ⟨by decide, 159801, ?_, by decide⟩, 2, 25281, ⟨by decide, ?_⟩, by decide⟩
    · exact Path.long (next := 18961) (by decide) (Path.long (next := 25281) (by decide) (Path.stop 25281))
    · exact Path.long (next := 134833) (by decide) (Path.long (next := 179777) (by decide)
        (Path.short (next := 119851) (by decide) (Path.long (next := 159801) (by decide) (Path.stop 159801))))
    · exact Path.long (next := 18961) (by decide) (Path.long (next := 25281) (by decide) (Path.stop 25281))

/-- The families recorded on page 3, before requiring the first limb to end at its vine. -/
theorem horizon_family_nodes (index : Nat) :
    Path [green, green, red, green] (37 + 648 * index) (57 + 1024 * index) ∧
    Path [red, red] (197 + 3456 * index) (87 + 1536 * index) ∧
    197 + 3456 * index = 4 * (49 + 864 * index) + 1 ∧
    349 + 6144 * index = 4 * (87 + 1536 * index) + 1 ∧
    3 * (465 + 8192 * index) + 1 = 4 * (349 + 6144 * index) ∧
    465 + 8192 * index = 8 * (57 + 1024 * index) + 9 := by
  refine ⟨?_, ?_, by omega, by omega, by omega, by omega⟩
  · exact Path.long (next := 49 + 864 * index) (by omega)
      (Path.long (next := 65 + 1152 * index) (by omega)
      (Path.short (next := 43 + 768 * index) (by omega)
      (Path.long (next := 57 + 1024 * index) (by omega) (Path.stop _))))
  · exact Path.short (next := 131 + 2304 * index) (by omega)
      (Path.short (next := 87 + 1536 * index) (by omega) (Path.stop _))

theorem horizon_backward_rows (index : Nat) :
    3 * (197 + 216 * (16 * index)) + 1 = 16 * (37 + 648 * index) := by omega

theorem horizon_exact_first_end (index : Nat) :
    (57 + 1024 * index) % 3 = 0 ↔ index % 3 = 0 := by omega

/-- The two row requirements on the middle limb cannot hold together. -/
theorem horizon_incompatible_rows (row : Nat) :
    ¬ (row % 48 = 0 ∧ row % 9 = 8) := by omega

theorem horizon_rows_for_third (index : Nat) :
    (197 + 216 * (8 + 9 * index)) = 1925 + 1944 * index := by omega

/-- Row 80 satisfies the move conditions but the earlier limb continues past the required vine. -/
theorem horizon_weaker_row :
    80 % 16 = 0 ∧ 80 % 9 = 8 ∧
    197 + 216 * 80 = 17477 ∧
    3277 = 37 + 648 * 5 ∧
    Path [green, green, red, green, red, green, red, green] 3277 4089 ∧
    Path [red, red] 17477 7767 ∧
    17477 = 4 * 4369 + 1 ∧ 31069 = 4 * 7767 + 1 ∧
    Path [green, green] 31069 55233 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, by decide, by decide, ?_⟩
  · exact Path.long (next := 4369) (by decide)
      (Path.long (next := 5825) (by decide)
      (Path.short (next := 3883) (by decide)
      (Path.long (next := 5177) (by decide)
      (Path.short (next := 3451) (by decide)
      (Path.long (next := 4601) (by decide)
      (Path.short (next := 3067) (by decide)
      (Path.long (next := 4089) (by decide) (Path.stop _))))))))
  · exact Path.short (next := 11651) (by decide) (Path.short (next := 7767) (by decide) (Path.stop _))
  · exact Path.long (next := 41425) (by decide) (Path.long (next := 55233) (by decide) (Path.stop _))


/-- Changing the last limb to a single long shoot allows the profiles to continue. -/
theorem horizon_single_long_comparison :
    Path firstProfile 44749 70713 ∧
    238661 = 4 * 59665 + 1 ∧
    Path middleProfile 238661 106071 ∧
    424285 = 4 * 106071 + 1 ∧
    Path [green] 424285 565713 ∧
    2262853 = 4 * 565713 + 1 ∧
    Path firstProfile 2262853 3575865 ∧
    70713 % 3 = 0 ∧ 106071 % 3 = 0 ∧
    565713 % 3 = 0 ∧ 3575865 % 3 = 0 := by
  refine ⟨(Path.long (next := 59665) (by decide) (Path.long (next := 79553) (by decide) (Path.short (next := 53035) (by decide) (Path.long (next := 70713) (by decide) (Path.stop 70713))))), by decide, (Path.short (next := 159107) (by decide) (Path.short (next := 106071) (by decide) (Path.stop 106071))), by decide,
    (Path.long (next := 565713) (by decide) (Path.stop 565713)), by decide, (Path.long (next := 3017137) (by decide) (Path.long (next := 4022849) (by decide) (Path.short (next := 2681899) (by decide) (Path.long (next := 3575865) (by decide) (Path.stop 3575865))))), by decide, by decide, by decide, by decide⟩

/-- Preservation of the linear comparison while the original limb takes a short shoot
and the current planted limb takes a shoot. -/
theorem horizon_comparison_shoot
    {multiplier offset original current nextOriginal nextCurrent nextMultiplier nextOffset factor : Nat}
    (hcurrent : current = multiplier * original + offset)
    (horiginalStep : 3 * nextOriginal + 1 = 2 * original)
    (hcurrentStep : 3 * nextCurrent + 1 = factor * current)
    (hmult : 2 * nextMultiplier = factor * multiplier)
    (hoff : 3 * nextOffset + 1 = factor * offset + nextMultiplier) :
    nextCurrent = nextMultiplier * nextOriginal + nextOffset := by
  have h1 : 3 * nextCurrent + 1 = factor * multiplier * original + factor * offset := by
    rw [hcurrentStep, hcurrent, Nat.mul_add, Nat.mul_assoc]
  have h2 : factor * multiplier * original =
      3 * (nextMultiplier * nextOriginal) + nextMultiplier := by
    rw [← hmult]
    calc
      2 * nextMultiplier * original = nextMultiplier * (2 * original) := by
        ac_rfl
      _ = nextMultiplier * (3 * nextOriginal + 1) := by rw [horiginalStep]
      _ = 3 * (nextMultiplier * nextOriginal) + nextMultiplier := by
        rw [Nat.mul_add, Nat.mul_one]
        ac_rfl
  omega

/-- Preservation of the linear comparison when the current node is a vine,
the current limb plants that vine, and the new limb takes a long shoot. -/
theorem horizon_comparison_planting
    {multiplier offset original current nextOriginal nextCurrent nextMultiplier nextOffset factor : Nat}
    (hcurrent : current = multiplier * original + offset)
    (horiginalStep : 3 * nextOriginal + 1 = factor * original)
    (hcurrentStep : 3 * nextCurrent + 1 = 4 * (4 * current + 1))
    (hmult : factor * nextMultiplier = 16 * multiplier)
    (hoff : 3 * nextOffset = 16 * offset + 3 + nextMultiplier) :
    nextCurrent = nextMultiplier * nextOriginal + nextOffset := by
  have h1 : 3 * nextCurrent = 16 * multiplier * original + 16 * offset + 3 := by
    rw [hcurrent] at hcurrentStep
    rw [Nat.mul_assoc]
    omega
  have h2 : 16 * multiplier * original =
      3 * (nextMultiplier * nextOriginal) + nextMultiplier := by
    rw [← hmult]
    calc
      factor * nextMultiplier * original = nextMultiplier * (factor * original) := by ac_rfl
      _ = nextMultiplier * (3 * nextOriginal + 1) := by rw [horiginalStep]
      _ = 3 * (nextMultiplier * nextOriginal) + nextMultiplier := by
        rw [Nat.mul_add, Nat.mul_one]
        ac_rfl
  omega

end Horizon
end LeanStructural
