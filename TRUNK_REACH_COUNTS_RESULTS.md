# Trunk reaches and upper arrivals: results

Source: the continuation of the shared conversation, the stored checker, and the stored builder sources of the trunk-reach note. The finished PDF is not on disk.

Module: `TrunkReachCounts.lean`. 16 theorems. Pure natural numbers, no Mathlib, no `sorry`, no `native_decide`. It builds with warnings as errors. All 16 theorems depend on no axioms.

The general term used here is reach, and the intervals between successive members of the trunk lineage are trunk reaches.

## Verdicts

| Claim | Verdict |
|---|---|
| Only red shoots can enter a trunk reach directly from above, and they always come from the immediately higher reach. | Confirmed for trunk reaches 0 through 7 by exhaustive listing. The general statement is consistent on paper. |
| Trunk reach 2, from 21 through 83, has arrivals 59, 63, 67, 71, 75, 79 and 83, with parents 89, 95, 101, 107, 113, 119 and 125, and branching levels 10, 39, 8, 37, 3, 11 and 40. | Confirmed and in Lean. |
| Each such arrival has a counterpart three reaches later, sharing the same branching grandparent and the same branching level whenever they connect to the trunk. | Confirmed for the seven arrivals of reach 2. The counterpart is (64y+35). |
| Among arrival levels 2 through 50, levels 4, 9, 14, 26, 38 and 50 are excluded in every trunk reach. Each of the other 43 levels has a branching grandparent that generates infinitely many arrivals. | Confirmed by the stored checker. The six exclusions are exact integer comparisons. The infinite families follow from the recurrence (64y+35), consistent on paper. |
| The complete two-red limb (2141 \to 1427 \to 951). | Confirmed and in Lean. Both steps are red, and 951 is a vine. |
| The two-red construction worked for all 43,689 starting odds tested above 1. | Confirmed. Those are the odd numbers from 3 up to the end of reach 7. |
| Every odd member above 1 in reach (k) has a two-red representative between reaches (k) and (k+30). | Confirmed for all odd starts from 3 to 19,999, where the largest observed span is 30. The general bound is consistent on paper. |
| Every odd number above 1 can be represented by such a vine in any chosen trunk reach at least 83 reaches higher. The 27 choices produce all 27 remainders modulo 27, and different starting members receive distinct slots. | Confirmed for start 75 and target reach 85: the 27 choices give all remainders modulo 27. For all 32 odd starts in reach 2 and target reach 85, the selected vines are distinct. The general statement is consistent on paper. |
| From 75, the last preparatory source is 803. The three shifts give sources 803, 51,413 and 3,290,453, children 535, 34,275 and 2,193,635, and seeds 8,770,901, 8,774,485 and 8,774,541, with first actions red, green and vine. | Confirmed. |
| If one starting member were disconnected, it would force at least two disconnected two-red vines in every reach 164 or more above it. | Consistent on paper. This is the case (h=2) of the gap (N \ge k+2+81h), since (2+81\cdot 2=164). |
| One missing member forces at least (3^t) missing two-red arrivals in every reach at least (3t+83) above it. The table gives distances 83, 86, 89, 98, 113 and 143 with counts 1, 3, 9, 243, 59,049 and 3,486,784,401. | The counts are (3^0, 3^1, 3^2, 3^5, 3^{10}) and (3^{20}), confirmed and in Lean. The forcing argument is consistent on paper. |
| Start 75 in reach 2 gives 59,049 distinct members of reach 32 and 59,049 distinct two-red vine arrivals in reach 115. | The reach arithmetic is confirmed: ten repetitions of three reaches move reach 2 to reach 32, and 83 further reaches give 115. The 59,049 constructions themselves were not rerun here. |
| The construction preserves connection status in both directions, so an independent argument is still needed to show that enough slots are connected to the trunk. | Consistent on paper. |

## Pages not read

The finished note Trunk-reaches.pdf is not on disk. The stored builder shows a 12-page note after two insertions. Builder sources were recovered for pages 5 through 12. Pages 1 through 4 were not stored.

Unread pages: 1, 2, 3 and 4.

## Earlier open items

The sinus-history surplus, 5 against 1, is not mentioned.

The sister-lineage open items are not resolved: reconstruction of a legal start from the converse, a lifting that realizes every divisor, and the full repeated-row bound.

The planting-horizon items still open are the full common-divisor identity, the geometric part of the colour test, the derivation of the two-gap summands, and the whole-lap rotation.

The section-level item still open is a sufficient bound for every section. The new counting rules give lower bounds on missing arrivals, but they do not by themselves prove coverage.

The missing checker options `--tail`, `--collar` and `--transfers` are not supplied by this share.
