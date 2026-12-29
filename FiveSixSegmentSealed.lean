import FourSegmentSealed

/-!
# FiveSixSegmentSealed: five- and six-segment green-start stands

Pure `Nat` formalization (`0 sorry`, standard axioms only).

* five-segment green-start word `G_a R_b G_c R_d G_e`
* six-segment green-start word `G_a R_b G_c R_d G_e R_f`

The published input is the set of bounds of Simons and de Weger for nontrivial positive
closed returns, passed as explicit hypotheses.
-/

namespace LeanStructural

/-! ## Part A: General red-run growth bound in pure `Nat` -/

/-- A red run from `start` to `finish`, `3^t * (finish + 1) = 2^t * (start + 1)`, whose end
satisfies `2^(t+1) ≤ finish + 1`, obeys `(start + 1)^5 ≤ (finish + 1)^8`. -/
theorem redRun_start_pow_le_finish_pow (t start finish : Nat)
    (hrun : 3 ^ t * (finish + 1) = 2 ^ t * (start + 1))
    (hend : 2 ^ (t + 1) ≤ finish + 1) :
    (start + 1) ^ 5 ≤ (finish + 1) ^ 8 := by
  have hcube : 2 ^ (3 * t + 3) ≤ (finish + 1) ^ 3 := by
    have := Nat.pow_le_pow_left hend 3
    rwa [← Nat.pow_mul, show (t + 1) * 3 = 3 * t + 3 by omega] at this
  have hbase : 243 ^ t ≤ 8 * 256 ^ t := by
    have h1 : 243 ^ t ≤ 256 ^ t := Nat.pow_le_pow_left (by decide) t
    omega
  have hkey : 243 ^ t ≤ (finish + 1) ^ 3 * 32 ^ t := by
    have e1 : 2 ^ (3 * t + 3) * 32 ^ t = 8 * 256 ^ t := by
      rw [show (32 : Nat) = 2 ^ 5 by decide, show (256 : Nat) = 2 ^ 8 by decide,
        ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add, show (8 : Nat) = 2 ^ 3 by decide,
        ← Nat.pow_add]
      congr 1
      omega
    calc 243 ^ t ≤ 8 * 256 ^ t := hbase
      _ = 2 ^ (3 * t + 3) * 32 ^ t := e1.symm
      _ ≤ (finish + 1) ^ 3 * 32 ^ t := Nat.mul_le_mul_right _ hcube
  have h5 := congrArg (fun x => x ^ 5) hrun
  simp only [Nat.mul_pow, ← Nat.pow_mul] at h5
  have e3 : 3 ^ (t * 5) = 243 ^ t := by
    rw [Nat.mul_comm, Nat.pow_mul]
  have e2 : 2 ^ (t * 5) = 32 ^ t := by
    rw [Nat.mul_comm, Nat.pow_mul]
  rw [e3, e2] at h5
  -- h5 : 243^t * (finish+1)^5 = 32^t * (start+1)^5
  have hchain : 32 ^ t * (start + 1) ^ 5 ≤ 32 ^ t * (finish + 1) ^ 8 := by
    calc 32 ^ t * (start + 1) ^ 5 = 243 ^ t * (finish + 1) ^ 5 := h5.symm
      _ ≤ ((finish + 1) ^ 3 * 32 ^ t) * (finish + 1) ^ 5 := Nat.mul_le_mul_right _ hkey
      _ = 32 ^ t * (finish + 1) ^ 8 := by
          rw [show 8 = 3 + 5 by decide, Nat.pow_add]
          ac_rfl
  exact Nat.le_of_mul_le_mul_left hchain (Nat.pow_pos (by decide))



/-- Passing from one red-run end to the previous red-run end (reverse limb order) raises
`+1` to the powers `5` and `8`: the red run itself gives `(start+1)^5 ≤ (end+1)^8`, and the
non-red steps between runs do not decrease, so the previous end is at most the start. -/
theorem previous_redRunEnd_pow_le (t start finish prevEnd : Nat)
    (hrun : 3 ^ t * (finish + 1) = 2 ^ t * (start + 1))
    (hend : 2 ^ (t + 1) ≤ finish + 1)
    (hprev : prevEnd ≤ start) :
    (prevEnd + 1) ^ 5 ≤ (finish + 1) ^ 8 :=
  Nat.le_trans (Nat.pow_le_pow_left (by omega) 5) (redRun_start_pow_le_finish_pow t start finish hrun hend)

/-- **Three red-run ends chained from the least one.** If `E0` is the least red-run end and the
ends `E1`, `E2` follow it in reverse limb order, with run lengths `t0, t1, t2`, then
`2^(25 * (t0 + t1 + t2 + 3)) ≤ (E0 + 1)^129`. -/
theorem three_redRunEnds_chain (E0 E1 E2 t0 t1 t2 : Nat)
    (h0 : 2 ^ (t0 + 1) ≤ E0 + 1)
    (h1 : 2 ^ (t1 + 1) ≤ E1 + 1)
    (h2 : 2 ^ (t2 + 1) ≤ E2 + 1)
    (c1 : (E1 + 1) ^ 5 ≤ (E0 + 1) ^ 8)
    (c2 : (E2 + 1) ^ 5 ≤ (E1 + 1) ^ 8) :
    2 ^ (25 * (t0 + t1 + t2 + 3)) ≤ (E0 + 1) ^ 129 := by
  have a0 : 2 ^ (25 * (t0 + 1)) ≤ (E0 + 1) ^ 25 := by
    have := Nat.pow_le_pow_left h0 25
    rw [← Nat.pow_mul, Nat.mul_comm] at this; exact this
  have a1 : 2 ^ (25 * (t1 + 1)) ≤ (E0 + 1) ^ 40 := by
    have s1 : 2 ^ (5 * (t1 + 1)) ≤ (E1 + 1) ^ 5 := by
      have := Nat.pow_le_pow_left h1 5
      rw [← Nat.pow_mul, Nat.mul_comm] at this; exact this
    have s2 : 2 ^ (5 * (t1 + 1) * 5) ≤ ((E0 + 1) ^ 8) ^ 5 := by
      have := Nat.pow_le_pow_left (Nat.le_trans s1 c1) 5
      rwa [← Nat.pow_mul] at this
    rw [← Nat.pow_mul] at s2
    rw [show 5 * (t1 + 1) * 5 = 25 * (t1 + 1) by omega, show 8 * 5 = 40 by decide] at s2
    exact s2
  have a2 : 2 ^ (25 * (t2 + 1)) ≤ (E0 + 1) ^ 64 := by
    have s1 : 2 ^ (25 * (t2 + 1)) ≤ (E2 + 1) ^ 25 := by
      have := Nat.pow_le_pow_left h2 25
      rw [← Nat.pow_mul, Nat.mul_comm] at this; exact this
    have s2 : (E2 + 1) ^ 25 ≤ (E1 + 1) ^ 40 := by
      have := Nat.pow_le_pow_left c2 5
      rw [← Nat.pow_mul, ← Nat.pow_mul] at this
      exact this
    have s3 : (E1 + 1) ^ 40 ≤ (E0 + 1) ^ 64 := by
      have := Nat.pow_le_pow_left c1 8
      rw [← Nat.pow_mul, ← Nat.pow_mul] at this
      exact this
    exact Nat.le_trans s1 (Nat.le_trans s2 s3)
  calc 2 ^ (25 * (t0 + t1 + t2 + 3))
      = 2 ^ (25 * (t0 + 1)) * 2 ^ (25 * (t1 + 1)) * 2 ^ (25 * (t2 + 1)) := by
        rw [← Nat.pow_add, ← Nat.pow_add]
        congr 1
        omega
    _ ≤ (E0 + 1) ^ 25 * (E0 + 1) ^ 40 * (E0 + 1) ^ 64 :=
        Nat.mul_le_mul (Nat.mul_le_mul a0 a1) a2
    _ = (E0 + 1) ^ 129 := by
        rw [← Nat.pow_add, ← Nat.pow_add]



set_option exponentiation.threshold 1000000
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- Base comparison at `n = 10^8`. -/
theorem poly_vs_two_pow_base : (100000000 : Nat) ^ 18447 ≤ 2 ^ 100000000 := by
  have h10 : (10 : Nat) ^ 147576 ≤ 2 ^ 590304 := by
    calc (10 : Nat) ^ 147576 ≤ 16 ^ 147576 := Nat.pow_le_pow_left (by decide) _
      _ = 2 ^ 590304 := by rw [show (16 : Nat) = 2 ^ 4 by decide, ← Nat.pow_mul]
  calc (100000000 : Nat) ^ 18447 = 10 ^ 147576 := by
        rw [show (100000000 : Nat) = 10 ^ 8 by decide, ← Nat.pow_mul]
    _ ≤ 2 ^ 590304 := h10
    _ ≤ 2 ^ 100000000 := Nat.pow_le_pow_right (by decide) (by decide)

/-- `n^18447 ≤ 2^n` for every `n ≥ 10^8`. -/
theorem poly_vs_two_pow (n : Nat) (hn : n ≥ 100000000) : n ^ 18447 ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hb : n + 1 = 100000000
    · rw [hb]; exact poly_vs_two_pow_base
    · have hn' : n ≥ 100000000 := by omega
      have ih' := ih hn'
      have hgrow : (n + 1) ^ 18447 ≤ 2 * n ^ 18447 :=
        succ_pow_le_two_mul 18447 n (by omega) (by omega)
      calc (n + 1) ^ 18447 ≤ 2 * n ^ 18447 := hgrow
        _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left _ ih'
        _ = 2 ^ (n + 1) := by rw [Nat.pow_succ]; ac_rfl

/-- **Numerical contradiction for at most three red runs.** If the least odd term `U ≥ 1`
satisfies the three-run chain bound `2^(25*(B+3)) ≤ (U+1)^129` and the published upper bound
`U^10 < 500^10 * n^143`, while the red steps satisfy `2 * n < 5 * B` and `n > 10^8`,
this is impossible. -/
theorem three_redRuns_bound_contradiction (n B U : Nat) (hU : U ≥ 1)
    (hchain : 2 ^ (25 * (B + 3)) ≤ (U + 1) ^ 129)
    (hupp : U ^ 10 < 500 ^ 10 * n ^ 143)
    (hn : n > 100000000) (hB : 2 * n < 5 * B) : False := by
  have hU2 : U + 1 ≤ 2 * U := by omega
  have h1 : 2 ^ (25 * (B + 3)) ≤ 2 ^ 129 * U ^ 129 := by
    calc 2 ^ (25 * (B + 3)) ≤ (U + 1) ^ 129 := hchain
      _ ≤ (2 * U) ^ 129 := Nat.pow_le_pow_left hU2 129
      _ = 2 ^ 129 * U ^ 129 := Nat.mul_pow _ _ _
  have hexp : 129 ≤ 25 * (B + 3) := by omega
  have h2 : 2 ^ (25 * (B + 3) - 129) ≤ U ^ 129 := by
    have hs : 2 ^ (25 * (B + 3)) = 2 ^ 129 * 2 ^ (25 * (B + 3) - 129) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hs] at h1
    exact Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos (by decide))
  have h3 : 2 ^ (10 * (25 * (B + 3) - 129)) ≤ (U ^ 10) ^ 129 := by
    have := Nat.pow_le_pow_left h2 10
    rw [← Nat.pow_mul, ← Nat.pow_mul] at this
    rw [Nat.mul_comm (25 * (B + 3) - 129) 10] at this
    rw [← Nat.pow_mul]
    exact this
  have h4 : (U ^ 10) ^ 129 < (500 ^ 10 * n ^ 143) ^ 129 :=
    Nat.pow_lt_pow_left hupp (by decide)
  have h5 : (500 ^ 10 * n ^ 143) ^ 129 = 500 ^ 1290 * n ^ 18447 := by
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
  rw [h5] at h4
  have h6 : 2 ^ (10 * (25 * (B + 3) - 129)) < 500 ^ 1290 * n ^ 18447 :=
    Nat.lt_of_le_of_lt h3 h4
  -- upper bound the right side by a power of two
  have h500 : (500 : Nat) ^ 1290 ≤ 2 ^ 11610 := by
    calc (500 : Nat) ^ 1290 ≤ 512 ^ 1290 := Nat.pow_le_pow_left (by decide) _
      _ = 2 ^ 11610 := by rw [show (512 : Nat) = 2 ^ 9 by decide, ← Nat.pow_mul]
  have hn' : n ^ 18447 ≤ 2 ^ n := poly_vs_two_pow n (by omega)
  have h7 : 500 ^ 1290 * n ^ 18447 ≤ 2 ^ (11610 + n) := by
    calc 500 ^ 1290 * n ^ 18447 ≤ 2 ^ 11610 * 2 ^ n := Nat.mul_le_mul h500 hn'
      _ = 2 ^ (11610 + n) := by rw [← Nat.pow_add]
  have h8 : 2 ^ (10 * (25 * (B + 3) - 129)) < 2 ^ (11610 + n) :=
    Nat.lt_of_lt_of_le h6 h7
  have h9 : 10 * (25 * (B + 3) - 129) < 11610 + n :=
    (Nat.pow_lt_pow_iff_right (by decide)).mp h8
  omega



/-! ## Part B: Step and run facts on successful walks -/

/-- Splitting off the last step of a run. -/
theorem replicate_succ_last {α : Type} (x : α) (n : Nat) :
    List.replicate (n + 1) x = List.replicate n x ++ [x] := by
  rw [show n + 1 = n + 1 from rfl, ← List.replicate_append_replicate]
  simp

/-- The source of a successful shoot is odd. -/
theorem applyStep_source_odd {step : SegmentStep} {source target : Nat}
    (h : applyStep step source = some target) : source % 2 = 1 := by
  cases step with
  | shortStep =>
    simp [applyStep, shortShoot] at h
    exact h.1.1
  | longStep =>
    simp [applyStep, longShoot] at h
    exact h.1.1

/-- Every node of a successful walk is odd, including the starting node, provided the walk
has at least one step. -/
theorem followWord_source_odd {step : SegmentStep} {rest : LimbWord} {source target : Nat}
    (h : followWord (step :: rest) source = some target) : source % 2 = 1 := by
  simp only [followWord] at h
  cases hStep : applyStep step source with
  | none => rw [hStep] at h; simp at h
  | some mid => exact applyStep_source_odd hStep

theorem followWord_replicate_short_source_odd (n start target : Nat) (hn : n ≥ 1)
    (h : followWord (List.replicate n SegmentStep.shortStep) start = some target) :
    start % 2 = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [List.replicate_succ] at h
  exact followWord_source_odd h

theorem followWord_replicate_long_source_odd (n start target : Nat) (hn : n ≥ 1)
    (h : followWord (List.replicate n SegmentStep.longStep) start = some target) :
    start % 2 = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [List.replicate_succ] at h
  exact followWord_source_odd h

/-- A red run does not increase its node. -/
theorem redRun_nonincreasing (n start target : Nat)
    (h : followWord (List.replicate n SegmentStep.shortStep) start = some target) :
    target ≤ start := by
  have hid := redRun_identity n start target h
  have hpow : 2 ^ n ≤ 3 ^ n := Nat.pow_le_pow_left (by decide) n
  have : 2 ^ n * (target + 1) ≤ 3 ^ n * (target + 1) := Nat.mul_le_mul_right _ hpow
  have hid' : 3 ^ n * (target + 1) = 2 ^ n * (start + 1) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one]; exact hid
  rw [hid'] at this
  have := Nat.le_of_mul_le_mul_left this (Nat.pow_pos (by decide) : 0 < 2 ^ n)
  omega

/-- The red-run identity in product form. -/
theorem redRun_plus_eq (n start target : Nat)
    (h : followWord (List.replicate n SegmentStep.shortStep) start = some target) :
    3 ^ n * (target + 1) = 2 ^ n * (start + 1) := by
  have hid := redRun_identity n start target h
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one]; exact hid

/-- Splitting the last red shoot off a red run of length `f ≥ 1`. -/
theorem redRun_split_last (f s bearer : Nat) (hf : f ≥ 1)
    (h : followWord (List.replicate f SegmentStep.shortStep) s = some bearer) :
    ∃ zPrev, followWord (List.replicate (f - 1) SegmentStep.shortStep) s = some zPrev ∧
      applyStep SegmentStep.shortStep zPrev = some bearer := by
  obtain ⟨m, rfl⟩ : ∃ m, f = m + 1 := ⟨f - 1, by omega⟩
  rw [replicate_succ_last] at h
  obtain ⟨zPrev, hz, hlast⟩ := followWord_append_split h
  simp only [Nat.add_sub_cancel]
  refine ⟨zPrev, hz, ?_⟩
  cases hStep : applyStep SegmentStep.shortStep zPrev with
  | none => simp [followWord, hStep] at hlast
  | some b =>
    simp [followWord, hStep] at hlast
    rw [hlast]

/-- Splitting the last green shoot off a green run of length `e ≥ 1`. -/
theorem greenRun_split_last (e z bearer : Nat) (he : e ≥ 1)
    (h : followWord (List.replicate e SegmentStep.longStep) z = some bearer) :
    ∃ gPrev, followWord (List.replicate (e - 1) SegmentStep.longStep) z = some gPrev ∧
      applyStep SegmentStep.longStep gPrev = some bearer := by
  obtain ⟨m, rfl⟩ : ∃ m, e = m + 1 := ⟨e - 1, by omega⟩
  rw [replicate_succ_last] at h
  obtain ⟨gPrev, hg, hlast⟩ := followWord_append_split h
  simp only [Nat.add_sub_cancel]
  refine ⟨gPrev, hg, ?_⟩
  cases hStep : applyStep SegmentStep.longStep gPrev with
  | none => simp [followWord, hStep] at hlast
  | some b =>
    simp [followWord, hStep] at hlast
    rw [hlast]



/-! ## Part C: Five-segment green-start stand `G_a R_b G_c R_d G_e` -/

/-- Five-segment green-start limb word `G_a R_b G_c R_d G_e`. -/
def fiveSegWord (a b c d e : Nat) : LimbWord :=
  List.replicate a SegmentStep.longStep ++ List.replicate b SegmentStep.shortStep ++
    List.replicate c SegmentStep.longStep ++ List.replicate d SegmentStep.shortStep ++
    List.replicate e SegmentStep.longStep

theorem fiveSegWord_length (a b c d e : Nat) :
    (fiveSegWord a b c d e).length = a + b + c + d + e := by
  simp [fiveSegWord, List.length_append, List.length_replicate]
  omega

theorem fiveSegWord_totalDoublings (a b c d e : Nat) :
    totalDoublings (fiveSegWord a b c d e) = 2 * a + b + 2 * c + d + 2 * e := by
  simp only [fiveSegWord, totalDoublings_append, totalDoublings_replicate_long,
    totalDoublings_replicate_short]

theorem fiveSegWord_take_length (a b c d e : Nat) :
    (fiveSegWord a b c d e).take (a + b + c + d + e) = fiveSegWord a b c d e := by
  rw [← fiveSegWord_length a b c d e]
  exact List.take_length

/-- Splitting a successful five-segment walk into its five runs. -/
theorem fiveSeg_walk_split (a b c d e seed bearer : Nat)
    (hWalk : followWord (fiveSegWord a b c d e) seed = some bearer) :
    ∃ u v w z,
      followWord (List.replicate a SegmentStep.longStep) seed = some u ∧
      followWord (List.replicate b SegmentStep.shortStep) u = some v ∧
      followWord (List.replicate c SegmentStep.longStep) v = some w ∧
      followWord (List.replicate d SegmentStep.shortStep) w = some z ∧
      followWord (List.replicate e SegmentStep.longStep) z = some bearer := by
  unfold fiveSegWord at hWalk
  rw [List.append_assoc, List.append_assoc, List.append_assoc] at hWalk
  obtain ⟨u, hu, hRest1⟩ := followWord_append_split hWalk
  obtain ⟨v, hv, hRest2⟩ := followWord_append_split hRest1
  obtain ⟨w, hw, hRest3⟩ := followWord_append_split hRest2
  obtain ⟨z, hz, he⟩ := followWord_append_split hRest3
  exact ⟨u, v, w, z, hu, hv, hw, hz, he⟩

/-- **Universal shrinking sealing** of the five-segment green-start stand. -/
theorem fiveSeg_shrinking_sealed (a b c d e seed : Nat)
    (hShrink : 2 ^ (2 * a + b + 2 * c + d + 2 * e + 2) ≤ 3 ^ (a + b + c + d + e)) :
    ¬ selfGrafting (fiveSegWord a b c d e) seed (a + b + c + d + e) := by
  apply all_shrinking_scion_candidates_sealed
  rw [fiveSegWord_take_length, fiveSegWord_totalDoublings, fiveSegWord_length]
  exact hShrink

/-- If the Created Seed differs from the Starting Seed on every successful walk to the bearer,
the vine-tip scion candidate is sealed. -/
theorem fiveSeg_sealed_of_createdSeed_ne (a b c d e seed : Nat)
    (hNe : ∀ bearer, followWord (fiveSegWord a b c d e) seed = some bearer →
      sprout bearer ≠ seed) :
    ¬ selfGrafting (fiveSegWord a b c d e) seed (a + b + c + d + e) := by
  intro hGraft
  rcases hGraft with ⟨_, _, bearer, hNode, hSprout⟩
  unfold nodeAtStep at hNode
  rw [fiveSegWord_take_length] at hNode
  exact hNe bearer hNode hSprout

/-- The merged last green shoot and Created Seed step: `3 * seed + 1 = 16 * gPrev`. -/
theorem fiveSeg_combined_step (gPrev bearer seed : Nat)
    (hLast : applyStep SegmentStep.longStep gPrev = some bearer)
    (hClose : sprout bearer = seed) :
    3 * seed + 1 = 16 * gPrev := by
  have hEq := applyStep_exact_equation hLast
  simp only [doublingCost] at hEq
  unfold sprout at hClose
  omega

/-- The merged step does not decrease a positive node. -/
theorem merged_green_step_nondecreasing {gPrev seed : Nat} (hg : gPrev ≥ 1)
    (h : 3 * seed + 1 = 16 * gPrev) : gPrev ≤ seed := by
  omega



/-- **The least red-run end of a closed five-segment walk is forced up by the longer red run.**
If the five-segment walk from `seed` succeeds and the Created Seed equals `seed`, then for
`U = min v z` (the ends of the red runs `b` and `d`) there is `p` with
`p + q = b + d`, `q ≤ p`, `(U + 1) * 3^p ≥ 2^(2p+1)` and `U ≥ 1`. -/
theorem fiveSeg_leastOdd_lower_bound (a b c d e seed bearer : Nat)
    (ha : a ≥ 1) (hb : b ≥ 1) (hc : c ≥ 1) (hd : d ≥ 1) (he : e ≥ 1)
    (hSeed : seed ≥ 1)
    (hWalk : followWord (fiveSegWord a b c d e) seed = some bearer)
    (hClose : sprout bearer = seed) :
    ∃ u v w z p q,
      followWord (List.replicate a SegmentStep.longStep) seed = some u ∧
      followWord (List.replicate b SegmentStep.shortStep) u = some v ∧
      followWord (List.replicate c SegmentStep.longStep) v = some w ∧
      followWord (List.replicate d SegmentStep.shortStep) w = some z ∧
      p + q = b + d ∧ q ≤ p ∧
      (min v z + 1) * 3 ^ p ≥ 2 ^ (2 * p + 1) ∧
      min v z ≥ 1 := by
  obtain ⟨u, v, w, z, hu, hv, hw, hz, hbear⟩ := fiveSeg_walk_split a b c d e seed bearer hWalk
  obtain ⟨gPrev, hg, hlast⟩ := greenRun_split_last e z bearer he hbear
  have hcomb := fiveSeg_combined_step gPrev bearer seed hlast hClose
  -- positivity and oddness
  have hseedOdd : seed % 2 = 1 :=
    followWord_replicate_long_source_odd a seed u ha hu
  have huOdd : u % 2 = 1 := followWord_replicate_short_source_odd b u v hb hv
  have hvOdd : v % 2 = 1 := followWord_replicate_long_source_odd c v w hc hw
  have hwOdd : w % 2 = 1 := followWord_replicate_short_source_odd d w z hd hz
  have hzOdd : z % 2 = 1 := followWord_replicate_long_source_odd e z bearer he hbear
  have huPos : u ≥ 1 := by omega
  have hvPos : v ≥ 1 := by omega
  have hwPos : w ≥ 1 := by omega
  have hzPos : z ≥ 1 := by omega
  -- growth along green runs and the merged step
  have hgu : seed ≤ u := greenRun_nondecreasing a seed u hSeed hu
  have hgw : v ≤ w := greenRun_nondecreasing c v w hvPos hw
  have hgz : z ≤ gPrev := greenRun_nondecreasing (e - 1) z gPrev hzPos hg
  have hgPos : gPrev ≥ 1 := by omega
  have hgs : gPrev ≤ seed := merged_green_step_nondecreasing hgPos hcomb
  have hzu : z ≤ u := by omega
  -- red runs
  have hred1 := redRun_plus_eq b u v hv
  have hred2 := redRun_plus_eq d w z hz
  by_cases hcase : d ≤ b
  · refine ⟨u, v, w, z, b, d, hu, hv, hw, hz, by omega, hcase, ?_, ?_⟩
    · have hy : 2 ^ (b + 1) ≤ v + 1 := redRun_plus_lower_bound b u v huOdd hred1
      exact two_red_runs_lower_bound_long b d _ v w z hcase rfl hy hgw hred2
    · have := Nat.min_le_left v z
      omega
  · have hcase' : b ≤ d := by omega
    refine ⟨u, v, w, z, d, b, hu, hv, hw, hz, by omega, hcase', ?_, ?_⟩
    · have hy : 2 ^ (d + 1) ≤ z + 1 := redRun_plus_lower_bound d w z hwOdd hred2
      have hmin : min v z = min z v := Nat.min_comm _ _
      rw [hmin]
      exact two_red_runs_lower_bound_long d b _ z u v hcase' rfl hy hzu hred1
    · have := Nat.min_le_left v z
      omega



/-- If the halving count `m = 2a+b+2c+d+2e+2` satisfies `5 * m < 8 * n`, the longer red run
of the five-segment closed walk satisfies `5 * p > n`. -/
theorem fiveSeg_longer_red_run_large (a b c d e p q : Nat)
    (hpq : p + q = b + d) (hqp : q ≤ p)
    (hm : 5 * (2 * a + b + 2 * c + d + 2 * e + 2) < 8 * (a + b + c + d + e)) :
    a + b + c + d + e < 5 * p := by
  omega

/-- Published bounds of Simons and de Weger, Acta Arithmetica 117 (2005), updated version 1.44
(31 August 2010), applied to the closed return of odd terms produced by a closed five-segment
green-start walk (Created Seed equal to the Starting Seed), with
* `oddCount = a + b + c + d + e`, the number of odd terms,
* `halvingCount = 2a + b + 2c + d + 2e + 2`, the number of halvings (the last green shoot and the
  Created Seed step merge into one step with four halvings),
* `leastOdd = min v z`, the smallest odd term, where `v` ends the first red run and `z` ends the
  second red run.

The three bounds are the integer forms of
* Corollary 2: `oddCount > 9.0240 * 10^8`, weakened here to `oddCount > 10^8`;
* Lemma 8: `halvingCount < 1.000001 * ratio * oddCount < 1.6 * oddCount`, written
  `5 * halvingCount < 8 * oddCount`;
* Corollary 13: `leastOdd < oddCount * exp (13.3 * (0.46057 + ln oddCount)) < 500 * oddCount^14.3`,
  written `leastOdd^10 < 500^10 * oddCount^143`.

They are passed as an explicit hypothesis, not declared as an axiom. -/
def SimonsDeWegerBoundsFiveSeg : Prop :=
  ∀ a b c d e seed bearer : Nat,
    a ≥ 1 → b ≥ 1 → c ≥ 1 → d ≥ 1 → e ≥ 1 → seed ≥ 1 →
    2 ^ (2 * a + b + 2 * c + d + 2 * e + 2) > 3 ^ (a + b + c + d + e) →
    followWord (fiveSegWord a b c d e) seed = some bearer →
    sprout bearer = seed →
    ∀ v z : Nat,
      (∃ u, followWord (List.replicate a SegmentStep.longStep) seed = some u ∧
        followWord (List.replicate b SegmentStep.shortStep) u = some v) →
      (∃ w, followWord (List.replicate c SegmentStep.longStep) v = some w ∧
        followWord (List.replicate d SegmentStep.shortStep) w = some z) →
      a + b + c + d + e > 100000000 ∧
      5 * (2 * a + b + 2 * c + d + 2 * e + 2) < 8 * (a + b + c + d + e) ∧
      (min v z) ^ 10 < 500 ^ 10 * (a + b + c + d + e) ^ 143

/-- **A closed outgrowing five-segment green-start walk is impossible**, assuming the published
bounds of Simons and de Weger. -/
theorem fiveSeg_closed_walk_impossible_of_simons_de_weger
    (hSdW : SimonsDeWegerBoundsFiveSeg)
    (a b c d e seed bearer : Nat)
    (ha : a ≥ 1) (hb : b ≥ 1) (hc : c ≥ 1) (hd : d ≥ 1) (he : e ≥ 1) (hSeed : seed ≥ 1)
    (hOut : 2 ^ (2 * a + b + 2 * c + d + 2 * e + 2) > 3 ^ (a + b + c + d + e))
    (hWalk : followWord (fiveSegWord a b c d e) seed = some bearer)
    (hClose : sprout bearer = seed) : False := by
  obtain ⟨u, v, w, z, p, q, hu, hv, hw, hz, hpq, hqp, hlow, hU⟩ :=
    fiveSeg_leastOdd_lower_bound a b c d e seed bearer ha hb hc hd he hSeed hWalk hClose
  obtain ⟨hn, hm, hupp⟩ := hSdW a b c d e seed bearer ha hb hc hd he hSeed hOut hWalk hClose v z
    ⟨u, hu, hv⟩ ⟨w, hw, hz⟩
  have hp := fiveSeg_longer_red_run_large a b c d e p q hpq hqp hm
  exact fourSeg_bound_contradiction (a + b + c + d + e) p (min v z) hU hlow hupp hn hp

/-- **Master sealing theorem for the five-segment green-start stand** (assuming the published
bounds of Simons and de Weger): every five-segment green-start vine-tip scion candidate
`G_a R_b G_c R_d G_e` with `a, b, c, d, e ≥ 1` is sealed, for every Starting Seed, whether the
column is shrinking or outgrowing. -/
theorem fiveSeg_complete_stand_sealed_of_simons_de_weger
    (hSdW : SimonsDeWegerBoundsFiveSeg)
    (a b c d e seed : Nat) (ha : a ≥ 1) (hb : b ≥ 1) (hc : c ≥ 1) (hd : d ≥ 1) (he : e ≥ 1) :
    ¬ selfGrafting (fiveSegWord a b c d e) seed (a + b + c + d + e) := by
  by_cases hShrink : 2 ^ (2 * a + b + 2 * c + d + 2 * e + 2) ≤ 3 ^ (a + b + c + d + e)
  · exact fiveSeg_shrinking_sealed a b c d e seed hShrink
  · have hOut : 2 ^ (2 * a + b + 2 * c + d + 2 * e + 2) > 3 ^ (a + b + c + d + e) := by omega
    intro hGraft
    have hSeed : seed ≥ 5 := seed_ge_five_of_selfGrafting hGraft
    rcases hGraft with ⟨_, _, bearer, hNode, hSprout⟩
    unfold nodeAtStep at hNode
    rw [fiveSegWord_take_length] at hNode
    exact fiveSeg_closed_walk_impossible_of_simons_de_weger hSdW a b c d e seed bearer
      ha hb hc hd he (by omega) hOut hNode hSprout



/-! ## Part D: Six-segment green-start stand `G_a R_b G_c R_d G_e R_f` -/

/-- Six-segment green-start limb word `G_a R_b G_c R_d G_e R_f`. -/
def sixSegWord (a b c d e f : Nat) : LimbWord :=
  List.replicate a SegmentStep.longStep ++ List.replicate b SegmentStep.shortStep ++
    List.replicate c SegmentStep.longStep ++ List.replicate d SegmentStep.shortStep ++
    List.replicate e SegmentStep.longStep ++ List.replicate f SegmentStep.shortStep

theorem sixSegWord_length (a b c d e f : Nat) :
    (sixSegWord a b c d e f).length = a + b + c + d + e + f := by
  simp [sixSegWord, List.length_append, List.length_replicate]
  omega

theorem sixSegWord_totalDoublings (a b c d e f : Nat) :
    totalDoublings (sixSegWord a b c d e f) = 2 * a + b + 2 * c + d + 2 * e + f := by
  simp only [sixSegWord, totalDoublings_append, totalDoublings_replicate_long,
    totalDoublings_replicate_short]

theorem sixSegWord_take_length (a b c d e f : Nat) :
    (sixSegWord a b c d e f).take (a + b + c + d + e + f) = sixSegWord a b c d e f := by
  rw [← sixSegWord_length a b c d e f]
  exact List.take_length

/-- Splitting a successful six-segment walk into its six runs. -/
theorem sixSeg_walk_split (a b c d e f seed bearer : Nat)
    (hWalk : followWord (sixSegWord a b c d e f) seed = some bearer) :
    ∃ u v w z s,
      followWord (List.replicate a SegmentStep.longStep) seed = some u ∧
      followWord (List.replicate b SegmentStep.shortStep) u = some v ∧
      followWord (List.replicate c SegmentStep.longStep) v = some w ∧
      followWord (List.replicate d SegmentStep.shortStep) w = some z ∧
      followWord (List.replicate e SegmentStep.longStep) z = some s ∧
      followWord (List.replicate f SegmentStep.shortStep) s = some bearer := by
  unfold sixSegWord at hWalk
  rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc] at hWalk
  obtain ⟨u, hu, hRest1⟩ := followWord_append_split hWalk
  obtain ⟨v, hv, hRest2⟩ := followWord_append_split hRest1
  obtain ⟨w, hw, hRest3⟩ := followWord_append_split hRest2
  obtain ⟨z, hz, hRest4⟩ := followWord_append_split hRest3
  obtain ⟨s, hs, hf⟩ := followWord_append_split hRest4
  exact ⟨u, v, w, z, s, hu, hv, hw, hz, hs, hf⟩

/-- **Universal shrinking sealing** of the six-segment green-start stand. -/
theorem sixSeg_shrinking_sealed (a b c d e f seed : Nat)
    (hShrink : 2 ^ (2 * a + b + 2 * c + d + 2 * e + f + 2) ≤ 3 ^ (a + b + c + d + e + f)) :
    ¬ selfGrafting (sixSegWord a b c d e f) seed (a + b + c + d + e + f) := by
  apply all_shrinking_scion_candidates_sealed
  rw [sixSegWord_take_length, sixSegWord_totalDoublings, sixSegWord_length]
  exact hShrink

/-- The merged last red shoot and Created Seed step: `3 * seed + 1 = 8 * zPrev`. -/
theorem sixSeg_combined_step (zPrev bearer seed : Nat)
    (hLast : applyStep SegmentStep.shortStep zPrev = some bearer)
    (hClose : sprout bearer = seed) :
    3 * seed + 1 = 8 * zPrev := by
  have hEq := applyStep_exact_equation hLast
  simp only [doublingCost] at hEq
  unfold sprout at hClose
  omega

/-- One red shoot, read backwards: `2 * (zPrev + 1) = 3 * (bearer + 1)`. -/
theorem red_step_plus (zPrev bearer : Nat)
    (hLast : applyStep SegmentStep.shortStep zPrev = some bearer) :
    2 * (zPrev + 1) = 3 * (bearer + 1) := by
  have hEq := applyStep_exact_equation hLast
  simp only [doublingCost] at hEq
  omega



/-- Output of a nonempty walk is odd. -/
theorem followWord_nonempty_output_odd {step : SegmentStep} {rest : LimbWord} {source target : Nat}
    (h : followWord (step :: rest) source = some target) : target % 2 = 1 := by
  simp only [followWord] at h
  cases hStep : applyStep step source with
  | none => rw [hStep] at h; simp at h
  | some mid =>
    rw [hStep] at h
    simp only [Option.bind_some] at h
    have hOdd := (applyStep_output_odd_pos hStep).1
    have hPos := (applyStep_output_odd_pos hStep).2
    exact (followWord_output_odd_pos hOdd hPos h).1





/-- **Three-run chain for a closed six-segment walk.** With `v`, `z`, `zPrev` the ends of the
red runs of lengths `b`, `d`, `f - 1`, the least of them satisfies the three-run chain bound. -/
theorem sixSeg_leastOdd_chain (a b c d e f seed bearer : Nat)
    (_ha : a ≥ 1) (hb : b ≥ 1) (hc : c ≥ 1) (hd : d ≥ 1) (he : e ≥ 1) (hf : f ≥ 1)
    (hSeed : seed ≥ 1)
    (hWalk : followWord (sixSegWord a b c d e f) seed = some bearer)
    (hClose : sprout bearer = seed) :
    ∃ v z zPrev,
      (∃ u, followWord (List.replicate a SegmentStep.longStep) seed = some u ∧
        followWord (List.replicate b SegmentStep.shortStep) u = some v) ∧
      (∃ w, followWord (List.replicate c SegmentStep.longStep) v = some w ∧
        followWord (List.replicate d SegmentStep.shortStep) w = some z) ∧
      (∃ s, followWord (List.replicate e SegmentStep.longStep) z = some s ∧
        followWord (List.replicate (f - 1) SegmentStep.shortStep) s = some zPrev) ∧
      2 ^ (25 * (b + d + (f - 1) + 3)) ≤ (min v (min z zPrev) + 1) ^ 129 ∧
      min v (min z zPrev) ≥ 1 := by
  obtain ⟨u, v, w, z, s, hu, hv, hw, hz, hs, hbear⟩ := sixSeg_walk_split a b c d e f seed bearer hWalk
  obtain ⟨zPrev, hzp, hlast⟩ := redRun_split_last f s bearer hf hbear
  have hcomb := sixSeg_combined_step zPrev bearer seed hlast hClose
  -- oddness
  have huOdd : u % 2 = 1 := followWord_replicate_short_source_odd b u v hb hv
  have hwOdd : w % 2 = 1 := followWord_replicate_short_source_odd d w z hd hz
  have hsOdd : s % 2 = 1 := followWord_replicate_short_source_odd f s bearer hf hbear
  have hvOdd : v % 2 = 1 := followWord_replicate_long_source_odd c v w hc hw
  have hzOdd : z % 2 = 1 := followWord_replicate_long_source_odd e z s he hs
  have hzpOdd : zPrev % 2 = 1 := applyStep_source_odd hlast
  have huPos : u ≥ 1 := by omega
  have hvPos : v ≥ 1 := by omega
  have hwPos : w ≥ 1 := by omega
  have hzPos : z ≥ 1 := by omega
  have hsPos : s ≥ 1 := by omega
  have hzpPos : zPrev ≥ 1 := by omega
  -- run identities
  have hred1 := redRun_plus_eq b u v hv
  have hred2 := redRun_plus_eq d w z hz
  have hred3 := redRun_plus_eq (f - 1) s zPrev hzp
  -- end lower bounds
  have hend1 : 2 ^ (b + 1) ≤ v + 1 := redRun_plus_lower_bound b u v huOdd hred1
  have hend2 : 2 ^ (d + 1) ≤ z + 1 := redRun_plus_lower_bound d w z hwOdd hred2
  have hend3 : 2 ^ ((f - 1) + 1) ≤ zPrev + 1 := redRun_plus_lower_bound (f - 1) s zPrev hsOdd hred3
  -- nondecreasing green runs and merged step
  have hgu : seed ≤ u := greenRun_nondecreasing a seed u hSeed hu
  have hgw : v ≤ w := greenRun_nondecreasing c v w hvPos hw
  have hgs : z ≤ s := greenRun_nondecreasing e z s hzPos hs
  have hzpSeed : zPrev ≤ seed := by omega
  have hzpv : zPrev ≤ u := by omega
  -- reverse-order links
  have link_zPrev_z : (z + 1) ^ 5 ≤ (zPrev + 1) ^ 8 :=
    previous_redRunEnd_pow_le (f - 1) s zPrev z hred3 hend3 hgs
  have link_z_v : (v + 1) ^ 5 ≤ (z + 1) ^ 8 :=
    previous_redRunEnd_pow_le d w z v hred2 hend2 hgw
  have link_v_zPrev : (zPrev + 1) ^ 5 ≤ (v + 1) ^ 8 :=
    previous_redRunEnd_pow_le b u v zPrev hred1 hend1 hzpv
  refine ⟨v, z, zPrev, ⟨⟨u, hu, hv⟩, ⟨w, hw, hz⟩, ⟨s, hs, hzp⟩, ?_, ?_⟩⟩
  · -- case on the least end
    by_cases h1 : v ≤ z ∧ v ≤ zPrev
    · have hmin : min v (min z zPrev) = v := Nat.min_eq_left (Nat.le_min.mpr h1)
      have hc := three_redRunEnds_chain v zPrev z b (f - 1) d hend1 hend3 hend2
        link_v_zPrev link_zPrev_z
      rw [hmin]
      have hsum : 25 * (b + (f - 1) + d + 3) = 25 * (b + d + (f - 1) + 3) := by omega
      rw [hsum] at hc
      exact hc
    · by_cases h2 : z ≤ v ∧ z ≤ zPrev
      · have hmin : min v (min z zPrev) = z := by rw [Nat.min_eq_left h2.2]; exact Nat.min_eq_right h2.1
        have hc := three_redRunEnds_chain z v zPrev d b (f - 1) hend2 hend1 hend3
          link_z_v link_v_zPrev
        rw [hmin]
        have hsum : 25 * (d + b + (f - 1) + 3) = 25 * (b + d + (f - 1) + 3) := by omega
        rw [hsum] at hc
        exact hc
      · have h3 : zPrev ≤ v ∧ zPrev ≤ z := by omega
        have hmin : min v (min z zPrev) = zPrev := by rw [Nat.min_eq_right h3.2]; exact Nat.min_eq_right h3.1
        have hc := three_redRunEnds_chain zPrev z v (f - 1) d b hend3 hend2 hend1
          link_zPrev_z link_z_v
        rw [hmin]
        have hsum : 25 * (f - 1 + d + b + 3) = 25 * (b + d + (f - 1) + 3) := by omega
        rw [hsum] at hc
        exact hc
  · have := Nat.min_le_left v (min z zPrev)
    omega




/-- If the halving count `m = 2a+b+2c+d+2e+f+2` satisfies `5 * m < 8 * n`, the red steps of the
six-segment closed walk (after the merge) satisfy `2 * n < 5 * (b + d + (f - 1))`. -/
theorem sixSeg_red_steps_large (a b c d e f : Nat) (hf : f ≥ 1)
    (hm : 5 * (2 * a + b + 2 * c + d + 2 * e + f + 2) < 8 * (a + b + c + d + e + f)) :
    2 * (a + b + c + d + e + f) < 5 * (b + d + (f - 1)) := by
  omega

/-- Published bounds of Simons and de Weger, Acta Arithmetica 117 (2005), updated version 1.44
(31 August 2010), applied to the closed return of odd terms produced by a closed six-segment
green-start walk (Created Seed equal to the Starting Seed), with
* `oddCount = a + b + c + d + e + f`, the number of odd terms,
* `halvingCount = 2a + b + 2c + d + 2e + f + 2`, the number of halvings (the last red shoot and
  the Created Seed step merge into one step with three halvings),
* `leastOdd = min v (min z zPrev)`, the smallest odd term, where `v` ends the first red run, `z`
  ends the second red run, and `zPrev` ends the shortened last red run (of length `f - 1`).

The three bounds are the integer forms of
* Corollary 2: `oddCount > 9.0240 * 10^8`, weakened here to `oddCount > 10^8`;
* Lemma 8: `halvingCount < 1.000001 * ratio * oddCount < 1.6 * oddCount`, written
  `5 * halvingCount < 8 * oddCount`;
* Corollary 13: `leastOdd < oddCount * exp (13.3 * (0.46057 + ln oddCount)) < 500 * oddCount^14.3`,
  written `leastOdd^10 < 500^10 * oddCount^143`.

They are passed as an explicit hypothesis, not declared as an axiom. -/
def SimonsDeWegerBoundsSixSeg : Prop :=
  ∀ a b c d e f seed bearer : Nat,
    a ≥ 1 → b ≥ 1 → c ≥ 1 → d ≥ 1 → e ≥ 1 → f ≥ 1 → seed ≥ 1 →
    2 ^ (2 * a + b + 2 * c + d + 2 * e + f + 2) > 3 ^ (a + b + c + d + e + f) →
    followWord (sixSegWord a b c d e f) seed = some bearer →
    sprout bearer = seed →
    ∀ v z zPrev : Nat,
      (∃ u, followWord (List.replicate a SegmentStep.longStep) seed = some u ∧
        followWord (List.replicate b SegmentStep.shortStep) u = some v) →
      (∃ w, followWord (List.replicate c SegmentStep.longStep) v = some w ∧
        followWord (List.replicate d SegmentStep.shortStep) w = some z) →
      (∃ s, followWord (List.replicate e SegmentStep.longStep) z = some s ∧
        followWord (List.replicate (f - 1) SegmentStep.shortStep) s = some zPrev) →
      a + b + c + d + e + f > 100000000 ∧
      5 * (2 * a + b + 2 * c + d + 2 * e + f + 2) < 8 * (a + b + c + d + e + f) ∧
      (min v (min z zPrev)) ^ 10 < 500 ^ 10 * (a + b + c + d + e + f) ^ 143

/-- **A closed outgrowing six-segment green-start walk is impossible**, assuming the published
bounds of Simons and de Weger. -/
theorem sixSeg_closed_walk_impossible_of_simons_de_weger
    (hSdW : SimonsDeWegerBoundsSixSeg)
    (a b c d e f seed bearer : Nat)
    (ha : a ≥ 1) (hb : b ≥ 1) (hc : c ≥ 1) (hd : d ≥ 1) (he : e ≥ 1) (hf : f ≥ 1)
    (hSeed : seed ≥ 1)
    (hOut : 2 ^ (2 * a + b + 2 * c + d + 2 * e + f + 2) > 3 ^ (a + b + c + d + e + f))
    (hWalk : followWord (sixSegWord a b c d e f) seed = some bearer)
    (hClose : sprout bearer = seed) : False := by
  obtain ⟨v, z, zPrev, hv, hz, hzp, hchain, hU⟩ :=
    sixSeg_leastOdd_chain a b c d e f seed bearer ha hb hc hd he hf hSeed hWalk hClose
  obtain ⟨hn, hm, hupp⟩ :=
    hSdW a b c d e f seed bearer ha hb hc hd he hf hSeed hOut hWalk hClose v z zPrev hv hz hzp
  have hB := sixSeg_red_steps_large a b c d e f hf hm
  exact three_redRuns_bound_contradiction (a + b + c + d + e + f) (b + d + (f - 1))
    (min v (min z zPrev)) hU hchain hupp hn hB

/-- **Master sealing theorem for the six-segment green-start stand** (assuming the published
bounds of Simons and de Weger): every six-segment green-start vine-tip scion candidate
`G_a R_b G_c R_d G_e R_f` with `a, b, c, d, e, f ≥ 1` is sealed, for every Starting Seed, whether
the column is shrinking or outgrowing. -/
theorem sixSeg_complete_stand_sealed_of_simons_de_weger
    (hSdW : SimonsDeWegerBoundsSixSeg)
    (a b c d e f seed : Nat)
    (ha : a ≥ 1) (hb : b ≥ 1) (hc : c ≥ 1) (hd : d ≥ 1) (he : e ≥ 1) (hf : f ≥ 1) :
    ¬ selfGrafting (sixSegWord a b c d e f) seed (a + b + c + d + e + f) := by
  by_cases hShrink : 2 ^ (2 * a + b + 2 * c + d + 2 * e + f + 2) ≤ 3 ^ (a + b + c + d + e + f)
  · exact sixSeg_shrinking_sealed a b c d e f seed hShrink
  · have hOut : 2 ^ (2 * a + b + 2 * c + d + 2 * e + f + 2) > 3 ^ (a + b + c + d + e + f) := by
      omega
    intro hGraft
    have hSeed : seed ≥ 5 := seed_ge_five_of_selfGrafting hGraft
    rcases hGraft with ⟨_, _, bearer, hNode, hSprout⟩
    unfold nodeAtStep at hNode
    rw [sixSegWord_take_length] at hNode
    exact sixSeg_closed_walk_impossible_of_simons_de_weger hSdW a b c d e f seed bearer
      ha hb hc hd he hf (by omega) hOut hNode hSprout

#print axioms fiveSeg_complete_stand_sealed_of_simons_de_weger
#print axioms sixSeg_complete_stand_sealed_of_simons_de_weger

end LeanStructural
