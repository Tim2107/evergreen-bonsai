# Blind-bud ancestry and branching levels: results

Source: the continuation of the shared conversation, the stored checker, and the stored builder sources of the ancestry note. The finished PDF is not on disk. Builder sources recover pages 12 through 15 of the 17-page note. Pages 1 through 11, 16 and 17 are unread.

Module: `BlindBudAncestryCounts.lean`. 20 theorems. Pure natural numbers, no Mathlib, no `sorry`, no `native_decide`. It builds with warnings as errors. Every theorem depends only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`, or on no axioms.

## Verdicts

| Claim | Verdict |
|---|---|
| The earlier repeated-crossing construction has a unique reverse rule. From a blind bud's row one can tell whether it came directly from below, through one green, or through two greens. Some rows fit none of these. | The stored checker implements this reverse rule and matches the forward construction for every cutoff from 1 through 500. Consistent on paper as a classification. |
| The remaining supplier types are exhaustive: blind bud (48t+45) with red supplier (12t+11); blind bud (96t+21) with seed supplier (24t+5); blind bud (96t+69) with green supplier (24t+17). | Confirmed and in Lean. For every row index at least 2, exactly one of these three families contains the blind bud. |
| A long sequence of one-green and two-green crossings can be redirected by the two routes that end six apart. | The checker confirms the six-unit identity and one 21-link reduction. The general redirection is consistent on paper. |
| If the supplier's immediate parent is reached by a red step in reverse, and an old path meets it there through a different child, the old member is at least 12 branching levels deeper than the blind bud. An infinite family attains 12, including levels 41 and 29. | The checker proves the lower bound for red index 1 and checks the example 110,591 at level 41 against blind bud 1,793,613 at level 29. Consistent on paper in general. |
| The minimum gap rises to 16 at the second parent and 18 at the third. The displayed table through meeting position 12 is 12, 16, 18, 19, 21, 23, 23, 23, 26, 26, 26, 28. | Confirmed by the stored checker through position 28. The displayed values are recorded in Lean only as an increasing list of those numbers, not as a proof of the gaps. |
| For cutoff 21, the original construction supplies two of the seven blind buds. Three others first meet an established path at 23, through 15. The remaining two meet at 19 and 1. | Confirmed by the checker. The seven buds are 357, 381, 405, 429, 453, 477 and 501. The contacts are 19, 23, 19, 23, 1, 19 and 23. |
| The collar path is 31 to 41 to 27, by green then red. Two plantings give 31 to 125 to 501. The members 31, 125 and 501 share parent 47 and level 39. | Confirmed and in Lean. |
| At cutoff 21, blind bud 501 first meets an old path at 23 from old start 15, levels 5 and 39. At cutoff 27 it can use 27, contact 47, levels 41 and 39. At cutoff 31 the collar 31 meets at 47, levels 39 and 39. | Confirmed by the checker. |
| A seed supplier occurs exactly when the row index is 1 modulo 4. Its earlier sister is ((3u−1)/2). Planting that sister gives the supplier, and the green child is (2u−1). | Confirmed and in Lean, under the hypothesis that the row index is at least 1 and is 1 modulo 4. |
| For final red length k at least 1, the row is (3^k)·m, the vine is (2^(k+1))·m − 1, and the blind bud is (24u−3). Odd k allows m = 7+12t. Even k allows m = 5+12t. The vine level minus the bud level is k+1. | Confirmed for k from 1 through 7 and t from 0 through 3. The level difference was checked on the first member of each length. |
| For k at least 2, the vine is at most (8u/9) − 1, hence below the cutoff, so every such row is supplied from below. The row spacing is 12·(3^k). Once the cutoff is at least 36·(3^k), the required interval is at least one spacing wide. | The inequality is confirmed on samples. The spacing comparison is confirmed for k from 2 through 7. The general supply statement is consistent on paper. |
| For k = 1, the collar, vine and bud are 31+54t, 27+48t and 501+864t. The window is 27+48t ≤ cutoff ≤ 31+54t. From t = 8 onward the windows touch or overlap, so every cutoff from 411 has at least one such row. | Confirmed for cutoffs 411 through 1199, including that the row lies in the required interval. The window endpoints are in Lean. |
| Even without the vine condition, rows with index 9 modulo 36 are supplied by two reds after the green, with old member (8u/9) − 1. | Confirmed for those rows below 200, and the multiplied identity is in Lean. |
| A meeting through a later sister at the immediate parent of the supplier has minimum level gap 12, for red, green and seed suppliers. The shortest such rows are u = 74734+177147t and old member b = 110591+262144t, requiring b ≤ cutoff < (3u/2). | The family is confirmed for t from 0 through 4, with level gap 12, and the row identity is in Lean. The bound 12 uses (3/2)^11 · (7/4) < 152, which is confirmed and in Lean. The claim that these are all shortest later-sister meetings is consistent on paper. |
| For two prescribed routes meeting at a common node, compatible row indices are empty or an arithmetic progression of spacing (2^E) · (3^(max(0, j−i−1))), where E is the supplier's halving count, i is its branching-step count, and j is the old member's branching-step count. | The stored checker enumerates all route pairs of length at most 2 with halving counts 1, 2 and 3, including incompatible pairs, and recovers the families of the displayed contacts for cutoffs 5, 21, 85 and 341. Consistent on paper in general. |
| The paths from 125 to 47 and from 27 through 41 and 31 to 47 have halving counts (3) and (1, 2, 1). The row spacing is 24. The pairs are u = 21+24t and b = 27+32t. | Confirmed for t from 0 through 3, and by the checker's progression function. |
| Several infinite coverage families and an exact spacing rule are established, but their combined coverage is not shown to exhaust every required slot. | Consistent. The note says the coverage question remains open. |

## Pages not read

Blind-bud-ancestry.pdf is not on disk.

Unread pages: 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16 and 17. Pages 12 through 15 were recovered from builder sources.

## Earlier open items

Whether every required arrival can be supplied from previously established connections remains open. The new part classifies reverse routes and gives infinite families, including collar families and later-sister families, but says their combined coverage is not shown to exhaust every required slot.

Whether every required run of consecutive blind buds contains a rooted member remains open. The seven buds for cutoff 21 are each connected in the worked example, but that is one cutoff, not a general rooted-run theorem.

The crest implication and the other ending families are not newly settled. The three transfer rules, the side induction, the section bound, the sinus-history surplus, the sister-lineage items, the planting-horizon items, and the missing checker options are not resolved by this share.
