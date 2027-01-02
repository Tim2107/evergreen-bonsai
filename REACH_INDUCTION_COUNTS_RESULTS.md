# Direct arrivals from above: results

Source: the continuation of the shared conversation and the stored builder sources of the reach-induction note. The finished PDF and the checker are not on disk. The builder sources cover all 12 pages.

Module: `ReachInductionCounts.lean`. 32 theorems. Pure natural numbers, no Mathlib, no `sorry`, no `native_decide`. It builds with warnings as errors. Every theorem depends only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`, or on no axioms.

## Verdicts

| Claim | Verdict |
|---|---|
| If every integer from 1 through the cutoff is rooted, coverage through four times the cutoff is equivalent to rooting every odd supplier five modulo six strictly between four and six times the cutoff, and equivalently to rooting the blind buds twenty-one modulo twenty-four strictly between sixteen and twenty-four times the cutoff. | Consistent on paper. The reduction uses the internal-loop argument on pages 3 through 6. |
| The index runs over integers above the floor of two thirds of the cutoff and at most the cutoff. The arrival is four times the index minus one, the supplier is six times the index minus one, and the blind bud is twenty-four times the index minus three. There are exactly the ceiling of one third of the cutoff many entries. | Confirmed for every cutoff from 1 through 39. The seven rows for cutoff 21 are in Lean. |
| When the cutoff begins a trunk reach, these blind buds are the first ceiling-of-one-third entries of the reach two steps higher, whose lower boundary is sixteen times the cutoff plus five. | Confirmed for trunk reaches 0 through 7. The boundary for cutoff 21 is in Lean. |
| For cutoff 21, the seven arrivals, suppliers and blind buds are 59/89/357, 63/95/381, 67/101/405, 71/107/429, 75/113/453, 79/119/477 and 83/125/501. | Confirmed and in Lean. |
| The displayed parent paths from 59, 79, 63, 71, 83 and 75, and the continuation from 91 to 23, are correct. 15 has odd parent 23. | Confirmed. |
| Of the 32 odd members of reach 2, 30 have last odd member 5 before 1, 21 is itself a trunk sister, and 75 has last odd member 85. | Confirmed by recomputing the contacts through reach 8. The sum 32 is in Lean. |
| An odd member at or below four times the cutoff whose parent is above that boundary is a red child, and the parent is the corresponding supplier. Every such child exceeds the cutoff. | Consistent on paper. |
| A seed inside the new interval comes from a member at or below the cutoff, so no member of a hypothetical internal loop is a seed. Both shoot colours occur on such a loop. | Consistent on paper. |
| At a crest, planting the preceding member gives three times the crest plus two, then two times the crest plus one, then four times the crest plus one, divided by three. The planting lies above four times the cutoff. If the second planted red does not land at or below that boundary, the crest is at least three times the cutoff. | The identities are confirmed and in Lean. The size comparison is consistent on paper. |
| The largest loop member is a crest. Every crest is odd and two modulo nine, so the largest is at least 11. One red and two greens from it exceed it. After the forced first transition, 81 divides the largest plus seven, so it is at least 74. After the second, 729 divides it, so it is at least 722. | Confirmed. The numerical bounds are in Lean. |
| From any crest above three quarters of the largest member, one red and three greens exceed the largest member. Every transition is therefore one red followed by one or two greens. | Consistent on paper for largest member at least 722. |
| The ten forced green counts are 1, 1, 2, 1, 2, 1, 1, 2, 1, 2. | Confirmed by recomputing the rejected ratios against 722. |
| After deleting the initial red-green-red and the final green, the remaining route and the planted route have the displayed endpoints, and the second endpoint is six above the first. | Confirmed. The constants and the difference of six are in Lean. |
| The omitted final green gives a member at most the largest loop member, and that member plus six is below the largest loop member when it is at least 722. The planted route starts above four times the cutoff and ends below it, so its first return is a rooted arrival. | The bound at 722 is confirmed and in Lean. The crossing argument is consistent on paper. It does not root an arrival that is itself unrooted. |
| Three tests give paths from the old interval: index nine modulo sixteen by planting twice; index divisible by 81 by five reds from the supplier; index one modulo eight, with the extra bound that nine times the index minus one is at most eight times the cutoff. | The identities are confirmed and in Lean. For cutoff 21 only index 17 meets one of the tests. |
| Keeping higher members of already established paths can justify later suppliers. An ordering in which each supplier meets an old path or an earlier supplier is sufficient. Reaching a blind bud by planting its own supplier is circular. | Consistent on paper. |
| For each step, the five members 19+81 step, 101+432 step, 67+288 step, 89+384 step and 59+256 step follow the stated operations. | Confirmed for steps 0 through 7 and in Lean for every step. |
| Both suppliers lie above four times the cutoff, and both arrivals lie in the new interval, whenever 19+81 step is at most the cutoff and the cutoff is at most 22+96 step. For every cutoff from 505 onward, the largest step with 19+81 step at most the cutoff works. | Confirmed for steps 0 through 39 and for cutoffs 505 through 4999. |
| For any positive arrival count, if the cutoff exceeds 36 to that power, one member at or below the cutoff supplies at least that many distinct arrivals. At least the floor of (cutoff minus one) divided by 36 to that power many lower starts have disjoint arrival sets. | The displayed cutoffs 37, 1,297, 46,657, 1,679,617 and 60,466,177 are confirmed and in Lean. Small scans for arrival counts 1, 2 and 3 found at least the stated number of starts, with distinct arrivals. The general count is consistent on paper. |
| At cutoff 87,381, the starts congruent to 181 modulo 729 in the interval above 84,934,753/1024 are six: 83,287, 84,016, 84,745, 85,474, 86,203 and 86,932. The first supplies 296,131, 263,227 and 233,979. The six starts give 18 distinct arrivals, out of 29,127 arrivals. | Confirmed and partly in Lean. |
| The coordinate three times the member plus one grows by four under planting, by less than two thirds under red and by less than four thirds under green. The largest prefix factor on the planted route is 1,048,576/19,683, which is below 64. | Confirmed and in Lean. |
| The arrival four to the power one more than the reach, minus one, has forced red parents given by three to the step times two to the complementary exponent, minus one, and the path contains two times three to the power twice the reach plus one, minus one. | Confirmed for reaches 1 through 5. The reach-2 value 485 is in Lean. |
| A whole nonconstant arithmetic progression is sufficient. A recursively sufficient set lets a finite interval inherit coverage from a smaller one. In the cited sieve lemma, removing only the digit pair (2, 2) leaves eight residue classes modulo 36, while requiring both digits to be zero or one leaves four. | Confirmed from the cited papers. |
| Every required arrival is supplied from previously established connections. | Not proved. The note says this remains open. |
| The word block is defined or renamed here. | The word does not occur in the new conversation text or in the recovered note pages. |

## Pages not read

Reach-induction.pdf is not on disk. Builder sources cover pages 1 through 12.

Unread pages: none, because every page source was recovered. The finished PDF itself was not opened.

## Earlier open items

The question whether every required run of consecutive blind buds contains a rooted member is not settled. The new reduction says that, once coverage through the cutoff is known, coverage through four times the cutoff is equivalent to rooting the corresponding suppliers or blind buds. It does not show that those blind buds are rooted.

The crest case is used inside the internal-loop argument: a crest is a green-to-red joint, and planting just before it forces one red followed by one or two greens. The earlier implication from the crest condition at one index to the crest condition at the previous index is not proved.

The other ending families modulo 24 are not treated separately. The reduction singles out blind buds, one of those families.

The three transfer rules and the trunk-connection argument remain open.

The side induction for the smallest missing member, the section bound for every section, the sinus-history surplus of 5 against 1, the sister-lineage items, the planting-horizon items, and the missing checker options are not resolved by this share.
