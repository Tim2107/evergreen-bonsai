import ShrinkingSealed

/-!
# StandsSealedUpTo511: sealing every stand with at most 511 segments against self-grafting

Pure Nat. The analytic input is the bound

  traversed segments + track operations >= 513

for the closed return produced by a self-grafting scion candidate. That bound is a derived bound (closed returns of shoots and track steps). It rests on
* Simons and de Weger, Acta Arithmetica 117 (2005), updated version 1.44 (2010), Corollary 13:
  least odd term < j * exp (13.3 * (0.46057 + ln n)), with j <= n local minima, hence < 500 * n^14.3;
* Barina, J. Supercomput. 81, 810 (2025): published computational verification up to 2^71, so the least odd term is >= 2^71.

Here the bound enters only as an explicit hypothesis, ClosedReturnSegmentTrackBound, never as an axiom.
The file proves the structural passage from that bound to the sealing of stands:
the path from the seed to the scion candidate is a prefix of the limb, and a prefix never has more
segments than the whole limb. With the single track operation that returns the scion candidate to its seed,
a stand with at most 511 segments would give at most 512, contradicting 513.

Scion positions covered, uniformly, because the argument only uses that the path to the bearer is a prefix:
* green-start stands: vine-tip scion candidate (the vine);
* red-start stands ending in green: neck scion candidate (the node directly before the vine);
* red-start stands ending in red: collar scion candidate (the node directly before the last green node,
  which itself sits at the joint into the final red run).
-/

namespace LeanStructural

/-- Number of segments (maximal runs of one shoot type) in a limb word. -/
def segmentCount : LimbWord → Nat
  | [] => 0
  | [_] => 1
  | step :: next :: rest =>
      if step = next then segmentCount (next :: rest) else segmentCount (next :: rest) + 1

theorem segmentCount_nil : segmentCount [] = 0 := rfl

theorem segmentCount_singleton (step : SegmentStep) : segmentCount [step] = 1 := rfl

theorem segmentCount_cons_cons (step next : SegmentStep) (rest : LimbWord) :
    segmentCount (step :: next :: rest) =
      if step = next then segmentCount (next :: rest) else segmentCount (next :: rest) + 1 := rfl


/-- A nonempty word has at least one segment. -/
theorem segmentCount_pos_of_ne_nil {word : LimbWord} (h : word ≠ []) : 1 ≤ segmentCount word := by
  cases word with
  | nil => exact absurd rfl h
  | cons step rest =>
    cases rest with
    | nil => simp [segmentCount]
    | cons next tail =>
      rw [segmentCount_cons_cons]
      by_cases hEq : step = next
      · rw [ite_eq_left hEq]
        have := segmentCount_pos_of_ne_nil (word := next :: tail) (by simp)
        omega
      · rw [ite_eq_right hEq]; omega

/-- A prefix never has more segments than the whole limb word. -/
theorem segmentCount_take_le (word : LimbWord) (k : Nat) :
    segmentCount (word.take k) ≤ segmentCount word := by
  induction word generalizing k with
  | nil => simp [segmentCount]
  | cons step rest ih =>
    cases k with
    | zero =>
      simp only [List.take_zero, segmentCount_nil]
      exact Nat.zero_le _
    | succ k =>
      simp only [List.take_succ_cons]
      cases rest with
      | nil =>
        cases k with
        | zero => simp [segmentCount]
        | succ k => simp [segmentCount]
      | cons next tail =>
        have hTail := ih k
        rw [segmentCount_cons_cons]
        cases hTake : (next :: tail).take k with
        | nil =>
          rw [hTake] at hTail
          simp only [segmentCount_nil] at hTail
          simp only [segmentCount_singleton]
          have hpos := segmentCount_pos_of_ne_nil (word := next :: tail) (by simp)
          by_cases hEq : step = next
          · rw [ite_eq_left hEq]; omega
          · rw [ite_eq_right hEq]; omega
        | cons t ts =>
          rw [hTake] at hTail
          rw [segmentCount_cons_cons]
          have hEq : t = next := by
            cases k with
            | zero => simp at hTake
            | succ k =>
              simp only [List.take_succ_cons, List.cons.injEq] at hTake
              exact hTake.1.symm
          subst hEq
          by_cases hEq2 : step = t
          · simp only [hEq2, ↓reduceIte]; exact hTail
          · simp only [hEq2, ↓reduceIte]; omega

/-- The closed-return bound, stated for self-grafting scion candidates.

If a limb self-grafts at bearerIdx, the prefix from the seed to that bearer, closed by the single
track operation createdSeed = 4 * bearer + 1 = seed, is a nontrivial closed return of odd terms.
The hypothesis says that this closed return traverses at least 513 segments and track operations
together, i.e. segmentCount (word.take bearerIdx) + 1 ≥ 513.

Source of the bound: a derived bound (closed returns of shoots and track steps), using
Simons-de Weger (2005/2010), Corollary 13, and Barina, J. Supercomputing 81 (2025), published computational verification up to 2^71.
It is an explicit hypothesis, not an axiom. -/
def ClosedReturnSegmentTrackBound : Prop :=
  ∀ (word : LimbWord) (seed bearerIdx : Nat),
    selfGrafting word seed bearerIdx →
    segmentCount (word.take bearerIdx) + 1 ≥ 513

/-- **Any self-grafting limb has at least 512 segments**, assuming the closed-return bound. -/
theorem selfGrafting_segmentCount_ge_512
    (hBound : ClosedReturnSegmentTrackBound)
    (word : LimbWord) (seed bearerIdx : Nat)
    (hSG : selfGrafting word seed bearerIdx) :
    512 ≤ segmentCount word := by
  have h := hBound word seed bearerIdx hSG
  have hPre := segmentCount_take_le word bearerIdx
  omega

/-- **Every stand with at most 511 segments is sealed against self-grafting**,
at every bearer position (vine-tip, neck, or collar), assuming the closed-return bound. -/
theorem stands_up_to_511_sealed_of_closed_return_bound
    (hBound : ClosedReturnSegmentTrackBound)
    (word : LimbWord) (seed bearerIdx : Nat)
    (hSegments : segmentCount word ≤ 511) :
    ¬ selfGrafting word seed bearerIdx := by
  intro hSG
  have := selfGrafting_segmentCount_ge_512 hBound word seed bearerIdx hSG
  omega

/-- Green-start stands with at most 511 segments: the vine-tip scion candidate is sealed. -/
theorem greenStart_stands_up_to_511_sealed
    (hBound : ClosedReturnSegmentTrackBound)
    (rest : LimbWord) (seed bearerIdx : Nat)
    (hSegments : segmentCount (SegmentStep.longStep :: rest) ≤ 511) :
    ¬ selfGrafting (SegmentStep.longStep :: rest) seed bearerIdx :=
  stands_up_to_511_sealed_of_closed_return_bound hBound _ seed bearerIdx hSegments

/-- Red-start stands with at most 511 segments: neck and collar scion candidates are sealed. -/
theorem redStart_stands_up_to_511_sealed
    (hBound : ClosedReturnSegmentTrackBound)
    (rest : LimbWord) (seed bearerIdx : Nat)
    (hSegments : segmentCount (SegmentStep.shortStep :: rest) ≤ 511) :
    ¬ selfGrafting (SegmentStep.shortStep :: rest) seed bearerIdx :=
  stands_up_to_511_sealed_of_closed_return_bound hBound _ seed bearerIdx hSegments

/-- Cross-limb form: if the traversed segments and the track operations of a closed return
sum to at least 513, then the traversed segments are at least 513 - trackOperations. -/
theorem crossLimb_traversed_segments_ge (traversedSegments trackOperations : Nat)
    (h : traversedSegments + trackOperations ≥ 513) :
    traversedSegments ≥ 513 - trackOperations := by
  omega

#print axioms stands_up_to_511_sealed_of_closed_return_bound
#print axioms greenStart_stands_up_to_511_sealed
#print axioms redStart_stands_up_to_511_sealed
#print axioms selfGrafting_segmentCount_ge_512

end LeanStructural

