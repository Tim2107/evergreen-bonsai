# Nurse, fork, canopy and tier: results

Source: the continuation of the shared conversation. There are no attachments, no checker and no note pages in the new part.

Module: `NurseForkCounts.lean`. 8 theorems. Pure natural numbers, no Mathlib, no `sorry`, no `native_decide`. It builds with warnings as errors. Every theorem depends on no axioms.

## Verdicts

| Claim | Verdict |
|---|---|
| Nurse means an already established member whose connection establishes that of another member. Fork means the first common ancestor of two paths. Canopy means all members above the current coverage boundary whose connection is already established through members below it. A coverage stand is a collection of tables describing which nurses can establish which target members. A tier is a fixed difference in branching level between nurse and target. | These are proposed names, not mathematical claims. No contradiction with the collar example. |
| At coverage boundary 27, 47 is the fork. The collar 31, the bearer 125 and the blind bud 501 meet there. The collar path runs 31 to 41 to 27. The bearer 125 has child 83, the arrival. | Confirmed and in Lean. 31, 125 and 501 share parent 47. The green child of 31 is 41, and the red child of 41 is 27. The bearer of 501 is 125, and the parent of 83 is 125. |
| The nurse 27 sits at branching level 41, and the blind bud 501 at branching level 39, so the relationship belongs to tier +2. | Confirmed by recomputing the parent paths. The difference 41 = 39 + 2 is in Lean. |
| A vine can be a nurse, although it cannot branch. | Consistent with the example: 27 is a vine and is the nurse at cutoff 27. |
| Every covered reach contributes to the canopy, and the canopy supplies members of subsequent reaches, which extend the canopy. The mathematical challenge is proving that this process fills every intervening reach. | The restatement is consistent with the earlier induction idea. The challenge is left open. |
| Whether an individual coverage relationship should be called a graft is left as a question, with a preference for keeping grafting reserved. | Not a mathematical claim. |

## Pages not read

This share does not supply Blind-bud-ancestry.pdf or any of its pages.

Unread pages of that note remain: 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16 and 17.

## Earlier open items

The combined coverage families are not shown to exhaust every required slot. The new part restates that filling every intervening reach is still the challenge.

Whether every required arrival is supplied from previously established connections, and whether every required run of consecutive blind buds contains a rooted member, remain open.

The crest implication, the other ending families, the three transfer rules, the side induction, the section bound, the sinus-history surplus, the sister-lineage items, the planting-horizon items, and the missing checker options are not resolved by this share.
