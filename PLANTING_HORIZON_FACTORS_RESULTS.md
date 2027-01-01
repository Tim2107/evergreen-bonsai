# Shared factors across plantings: results

Source: the continuation of the shared conversation, the stored checker, and the full 18-page note.

Module: `PlantingHorizonFactors.lean`. 59 theorems. Pure natural numbers, no Mathlib, no `sorry`, no `native_decide`. It builds with warnings as errors. 57 theorems depend on no axioms. `two_gap_split` uses `propext`. `below_seven_forty_five_not_split` uses `propext`, `Classical.choice` and `Quot.sound`.

## Verdicts

| Claim | Verdict |
|---|---|
| Three displayed routes each advance every legal seed by one modulo seven. Maps `(4096x − 5347)/729`, `(256x − 395)/81`, `(8192x − 48571)/6561`. Seeds 8,133,085 → 45,696,997, 40,493 → 127,973, 3,568,734,197 → 4,455,886,373, remainders 2 to 3, 5 to 6, 0 to 1. | Confirmed. The three maps, the seeds and the remainders are in Lean. |
| The three routes in that order send 1,808,710,606,832,383,045 to 40,102,953,379,285,003,813. | Confirmed by the stored checker. |
| The order comparison of the short collar and the long collar is 2,213,568 = 2^6 · 3^4 · 7 · 61. | Confirmed and in Lean. The later source edit changes the comparison wording to “J after A minus A after J”, which matches the displayed formula. The earlier wording had the opposite sign. |
| Short collar (16, 9, 11), long collar (16,384, 59,049, 249,179). Earlier and later losses 225,851 and 284,171. In the coordinate z = 11 − 7x, the short route multiplies by 56 and the long route by 36, and 56 ≡ 36^8 mod 61. | Confirmed. |
| 36 has order 30 modulo 61. Powers 15, 10 and 6 give −1, 47 and 20. 2^30 ≡ −1, 3^30 ≡ 1, (−1)^30 ≡ 1, 29^30 ≡ −1 mod 61. | Confirmed and in Lean. |
| 36^i + 29 · 36^j ≢ 0 mod 61 for every pair of exponents. | Confirmed by checking all 30 residues, and in Lean. |
| With 103 short collars and 46 long collars, 5h + 3 = 518 is divisible by 7 and 8h + v = 870 is divisible by 30. Also 2^1056 > 3^666. | Confirmed and in Lean. |
| The earlier and later changes cannot cancel in any order when 8h + v is a multiple of 30. Otherwise the test modulo seven still requires 5h + 3 divisible by 7. | Consistent on paper. The modular obstruction is checked. The passage from that obstruction to every placement is the written argument, not a Lean theorem. |
| Colour test: if the number of red shoots strictly between two swapped neighbouring pairs is even, the changed word cannot close, provided the original word is the identity modulo 61. | Consistent on paper. The listed powers 5, 5, 5, 5, 1, 11 and 8 add to 30. |
| Family G_(T−1) R G_(T−1) R P, transfer s. Shift ≡ 4(1 − g^s) mod K_T, g = 4/3, and gcd(4^T − 3^T, 4^s − 3^s) = 4^gcd(T,s) − 3^gcd(T,s). For T = 5 and s = 2, 781 divides the route count. | Confirmed for every split through T = 30 by direct evaluation. The general gcd identity is the Euclidean argument on the exponents, consistent on paper. 781 is in Lean. |
| Fixed stands use five segments for a green start, eight for a neck and nine for a collar, counting unused endings. | Confirmed on the displayed constructions: vine-tip 5, neck 8, collar 8 travelled segments plus the unused GR, hence 9. |
| Three routes with 664,552 travelled shoots each have multipliers strictly between 1 and 1.0002, and each planting shifts the seed by 35 modulo 49. | Confirmed for the period extension in the stored calculation: doublings 1,053,290, shoots 664,552, slope 1 and shift 35 modulo 49. The two inequalities are in Lean. The stored initial limb routine places those negative indices on different runs, so the literal indices only match a later arrangement of the runs. The counts themselves match. |
| Any finite list of modulus checks can be passed by routes in all four categories, with shapes reproduced for any chosen number of laps, while a higher power of 61 still fails. | Consistent on paper. The stored lift routine produces the stated periods for the sample checklists. The general construction for an arbitrary finite list is not formalized, and the later checker patches are not stored. |
| Moves of 2, 4 and 8 greens shift by 35, 21 and 42 modulo 49, summing to 0, and by 39, 361 and 262 modulo 379, summing to 283. | Confirmed and in Lean. |
| 4^14 − 3^14 = 263,652,487 = 49 · 379 · 14,197. | Confirmed and in Lean. |
| All six orders of the three transfers have shift 139,401,031 modulo K, pass modulo 49, and shift by 283 modulo 379. Positive seeds reproduce the shapes for three laps. | Confirmed computationally for all six orders, including positive seeds. The common shift 139,401,031 is in Lean. |
| If the smallest transfer is two and the largest is eight, with period 14, the number of changed limbs is 16u + 729v with u, v ≥ 1. Every mixture with fewer than 745 changed limbs is excluded, regardless of ordering or unchanged limbs. | The arithmetic split and the bound below 745 are in Lean, assuming the two positive divisible summands. The derivation that cancellation produces those summands is consistent on paper. |
| If the smallest transfer is two and every transfer stops at least two short of the period, cancellation needs at least 25 changed limbs. | Consistent on paper, as the case a = b = 2 of the two-gap rule: 16 + 9 = 25. |
| Nine moves of 2 and sixteen of 12 cancel the shift modulo K_14. The totals are 1,400 doublings and 700 shoots. | Confirmed. The shift modulo K_14 is 0. |
| Counting all 700 travelled shoots gives a larger modulus 4^700 − 3^700 that excludes every ordering of those 25 unextended routes. A positive seed reproduces the profiles for two laps. | Confirmed computationally. All 2,042,975 orderings have nonzero shift modulo 4^700 − 3^700, and every such shift shares the factor 37,270,179,214,807. The displayed order has a positive seed of 1,336 digits, shift 0 modulo K_14, and nonzero shift modulo the larger modulus. This exclusion is not in Lean. |
| A cancelled modular shift still leaves actual closure open. | Consistent. The 25-limb arrangement cancels modulo K_14 and does not return to its starting seed. |
| A lap whose red count is twice its planting count, measured on travelled shoots, cannot close, and the obstruction survives insertions that act as the identity modulo 4^n − 3^n. | Consistent on paper. The rotation argument gives a positive loss smaller than the modulus in some rotation. |
| GRRP, RGRP and RRGGP have six reds and three plantings, ten shoots, modulus 989,527. Seed 36,548,819,365 goes to 649,023,943,045, shift 460,341 modulo 989,527. Insertions G_10 and R_1260 preserve the shift. | Confirmed. The seed, the image and the shift are in Lean, as are the two insertion identities. |
| The four unrestricted categories remain open. | Consistent. Nothing in this share seals those categories in general. |

## Full 18-page note

All 18 pages were read. Pages 1–8 and 11–14 agree with the earlier checks. No numerical difference was found. Page 2 uses the corrected wording “J after A minus A after J”.

New module: `PlantingHorizonPages.lean`. 17 theorems. Pure natural numbers, no `sorry`, no `native_decide`. It builds with warnings as errors. Axioms are only `propext`, `Classical.choice` and `Quot.sound`, or none.

### Previously unread pages

| Claim | Verdict |
|---|---|
| Page 9: for any finite list of positive moduli, any positive number of laps and any of the four categories, there are routes and positive seeds that reproduce those shapes for that many laps and leave the seed unchanged modulo every listed modulus. A higher power of a chosen prime greater than three can still exclude closure. | Consistent on paper. The construction chooses a green period from the checklist and raises the detecting power. |
| Page 9: multiplying the green period by p adds exactly one factor of p to 4^s − 3^s. | Confirmed for the scanned primes 5, 7, 11 and 61 and periods below 40. The binomial argument is consistent on paper. |
| Page 10: transferring k s greens, with k from 0 through p − 1, gives shift congruent to −4 k w modulo p^(h+1). The composite shift is −4w times the sum of the chosen k. If that sum is nonzero modulo p, closure is impossible in every order. | Consistent on paper. For p = 7 and s = 2, the offsets 0 through 6 give shifts 0, 35, 21, 7, 42, 28 and 14 modulo 49, matching −4kw. |
| Page 10: offsets 1, 2 and 3 sum to 6, so no order closes. Offsets 1, 2 and 4 sum to 7, and pages 11–12 use a second test. | Confirmed: 6 is nonzero modulo 7, and 7 is zero modulo 7. |
| Page 15: a positive seed can be chosen so that the requested laps stay integral, agree modulo the checklist and modulo eight, and determine the unused endings. | Consistent on paper. |
| Page 15: the unused ending after initial reds followed by a green is one green and one fewer red, using R(P(x)) = 2G(x) + 1 and R(2y + 1) = 2R(y) + 1. | The first identity holds on the checked odd inputs. The ending rule is consistent on paper. |
| Page 16: checklist 2^8, 3^4 and 7, three laps, s = 2, T = 14, L = 42. The shift is 35 modulo 49. Seed digits are 72, 205, 206 and 473. Shifts modulo 256 and 81 are 0. The three separate shifts modulo 49 are 35, and all three in order shift by 7. | Confirmed with the stored witness routine. |
| Page 16: checklist 61, s = 15, T = 915, L = 3,660. Each route shifts by 122 modulo 3,721, and all three give 366. Every shift vanishes modulo 61. | Confirmed by modular evaluation. |
| Page 17: the three displayed routes have 664,552 travelled shoots and 1,053,290 doublings, multiplier strictly between 1 and 1.0002, and shift 35 modulo 49. | Confirmed and in Lean. |
| Page 17: the ratio of the green and red padding steps is irrational, so the multiplier can be brought arbitrarily close to one from above. | The irrationality is confirmed: a positive power of 4/3 cannot equal a positive power of 3/2, because one side is even and the other odd. That obstruction is in Lean. The density argument is consistent on paper. |
| Page 18: the table of sufficient exclusion conditions, and the checker options including `--transfers 14 2 4 8`. | Consistent with the earlier checks. The stored initial checker still lacks `--transfers`, and it has `--collars` rather than `--collar`, with no `--tail`. |
| Page 4: 148 choices for the later change, then 103 of the 147 remaining places for shorts. | Confirmed. |
| Page 14: the 25 limbs have 700 shoots and 50 reds. | Confirmed. |

### General arguments

| Argument | Status |
|---|---|
| Colour test | The power signs modulo 61 are in Lean, and a ratio whose 30th power is −1 cannot be congruent to −1. The geometric comparison of the two swaps remains on paper. |
| gcd(4^T − 3^T, 4^s − 3^s) = 4^gcd(T,s) − 3^gcd(T,s) | The subtraction identity and the fact that 3^b is coprime to 4^b − 3^b are in Lean. The Euclidean step is in Lean under the explicit hypothesis that multiplying by 3^b does not change the common divisor. The full identity for every pair of exponents is still not closed in Lean. |
| Cancellation step giving 16u + 729v | The split follows in Lean once the two positive divisible summands are given. The derivation that cancellation produces those summands remains on paper. |
| Whole-lap rotation | Only the last comparison is in Lean: if B ≤ K and B ≠ K then B < K. The rotation that produces the inequalities remains on paper. |


## Earlier open items

The sinus-history surplus discrepancy, 5 in the message against 1 in the checker, is not mentioned in the new part.

The open items from the previous sister-lineage note are not resolved here: reconstruction of a legal start from the converse, a lifting that realizes every divisor, and the full repeated-row bound.

The stored checker has `--collars`, not `--collar`, and has no `--tail`. Later patches are not stored, and `--transfers` is used later but is absent from the stored initial source. The missing `--tail` and `--collar` options remain missing.
