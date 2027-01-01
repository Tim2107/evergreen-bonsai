# Sister lineages — check of share 6b37c246

Source: messages after share 6b3786d6, extracted to `share_6b37c246_clean.md` (indices 3473–3673). The recovered code cells are in `share_6b37c246_src/`.

## Attachments and what could be read

The PDF itself is not embedded. The builder source recovered from the code cells writes pages 1–14, and the footer of that draft says 14. A later render reports 17 pages, and the closing message calls Sister-lineages.pdf a 17-page note. The additions that produced pages 15–17 are `apply_patch` calls, whose bodies are not stored. Tool output is redacted.

- Sister-lineages.pdf: 17 pages. Pages 1–14 are readable from the builder source. Pages 15–17 are not in the share.
- sister_lineages.py: the first version is recovered and `--check` passes. Later options `--tail` and `--collar` are called, but that updated source is not stored.
- sister-lineages.html: embedded in the closing message and recovered. It contains the closing-sister divisor test, including the route from 103 to the collar 31 and the RRGR collar stand.

The new part does not mention the sinus-history surplus for green limit 2. The earlier discrepancy, message 5 against checker 1, is unchanged.

## Claims

| # | Claim | Verdict |
|---|---|---|
| 1 | Sister seeds 1, 5, 21, 85 and 3, 13, 53, 213 are lineages. A shoot starts a lineage; its first planting is the base seed. | Confirmed. The lineage identifier, the odd part of 3x+1, is fixed along each list. |
| 2 | Distinct lineages never overlap, but members can share prime factors. 13 and 533 both contain 13. 85 and 725 both contain 5, with branching parents 1 and 17. | Confirmed. This corrects the suggestion that the rest of a lineage always has coprime factors to every other lineage. |
| 3 | A full limb with t shoots occurs once every 3^(t+1) sister positions. | Confirmed on the lineages of 1 and of 3 for every limb shape with at most 5 shoots, through 3^7 sister positions. |
| 4 | Reading past a vine: record V, plant once, take green. Every sequence of h observations occurs exactly once among every 3^h consecutive sisters. | Confirmed by the recovered checker for h from 1 to 5 on six lineages, and by recovering each position from its reading. |
| 5 | Shared initial observations are governed by the factor of 3 in the sister-position difference. Shifts from the lineage of 1 to the lineage of 3, for h = 1 to 7, are 2, 2, 11, 11, 11, 497, 1226. | Confirmed. |
| 6 | Within a known lineage, two observations distinguish all seeds below one million, and five observations suffice below 10^100. The horizon table is 4 seeds and 2 observations below 1,000; 9 and 2 below 1,000,000; 31 and 4 below 2^64; 165 and 5 below 10^100. | Confirmed by the horizon routine. |
| 7 | Increasing the horizon introduces successive factors 7, 1,387, 22,906,579,627, pairwise coprime. | The three displayed factors are confirmed: K_h = (4^(3^h) − 1) / 3^(h+1) gives 7, then 9,709 = 7 · 1,387, then 222,399,981,598,543 = 9,709 · 22,906,579,627. The pairwise-coprimality argument on page 5 is readable and consistent. The infinite statement is not formalized. |
| 8 | Sisters 5 and 1,398,101, nine apart, both read RV and reach 17 and 4,971,025. The difference is 2^9 · 9,709. | Confirmed. |
| 9 | The same finite history can occur at many distances from the trunk. A bound on branching level for rooted members does not assign levels inside a proposed closed return. | Page 6 is readable and consistent with the definitions. It does not supply the missing level bound. |
| 10 | Leaving the closing shoot and later sister choices open, one integer B from the fixed route tests every sister. If no positive divisor d of B makes d + 3^n a power of two with at least S+1 factors of two, every closing step fails. If B is prime, the only divisors are 1 and B. | The setup on pages 7–9 is readable and the four worked rows match direct computation. The general statement is not formalized. |
| 11 | Vine-tip fixed part GGRGGRRR: B = 31,315 = 5 · 6,263, most twos 3, need 13. Neck RGGRGGRR: B = 41,227 prime, most twos 2, need 13. Collar RRGGRGGR: B = 56,095 = 5 · 13 · 863, most twos 4, need 13. Cross-limb GGRGGRGGRRRRPGGRRR: B = 1,606,111,385 = 5 · 15,137 · 21,221, most twos 1, need 28. | Confirmed, including every divisor of each B. |
| 12 | Cross-limb short proof: every prime factor of B is 1 modulo 4, so every divisor is, and adding 3^18 gives exactly one factor of 2. | Confirmed for the three primes and for 3^18. The inference that every divisor is 1 modulo 4 follows. |
| 13 | The test keeps the trivial loop at 1. Control GG gives B = 37, and 37 + 27 = 64. | Confirmed. |
| 14 | The test agreed with 3,267 equations, with the closing step fixed separately. | The comparison output is redacted, and the later checker source is not stored. The count 3,267 was not reproduced. |
| 15 | Opposite-direction exceptional windows are excluded by divisibility, even when the discrepancy is arbitrarily many sister steps. Collar RRGGRRP has three-shoot window sums 4, 5, 5, 6, 5, 5. | The window sums are confirmed, and the recovered checker excludes the three displayed opposite examples. The general proof is on pages 10–11, which were read, and is consistent. Not formalized in full. |
| 16 | A repeated reference row followed by a different arrangement with the same totals can be excluded. If 11r ≤ 8(q−1), the circle cannot close. With 100 rows, 28 identical aligned copies suffice. | The losses 23, 49, 31, 19 and the divisor 2,617 are confirmed. 11 · 72 = 8 · 99, so the threshold holds with equality. The proof on pages 12–13 was read and is consistent. The inequality itself is not derived in Lean. |
| 17 | Actual shape matches: vine-tip 8,310,369,349 to 13,834,993,789; neck 7,697,839,349 to 12,815,261,885; collar 6,779,044,349 to 11,285,664,029; cross-limb 1,814,665,489,655,631,805 to 5,029,373,221,437,163,645. The planted seed has the required profile, and the route cannot close. | Confirmed by the recovered checker. |
| 18 | Collar at 31: the proposed parent divides the actual parent exactly, yet the route misses closure. | Confirmed from the recovered interactive page. The route from 103 to the collar 31 is GRGGRRRR. Its integer is 24,707 = 31 · 797. The divisor 797 gives 797 + 3^9 = 20,480 = 2^12 · 5, so twelve twos are available and twelve are needed, but the odd part is 5 rather than 1. The proposed parent is 31, and the branching parent of 103 is 155 = 5 · 31. |
| 19 | On the RRGR collar stand, limb 10 plants limb 18 and limb 64 plants limb 114. The first pair of branching parents is coprime; the second shares 5, the largest common factor this route allows. | Confirmed. Seeds are 557 + 1944 · limb. Branching parents 7,499 and 13,331 have gcd 1. Branching parents 46,865 and 83,315 have gcd 5. The fixed route of one red shoot has route integer 5. |
| 20 | The chain 3,124 → 5,554 → 9,874 → 17,554 shares the factor 5 at every transition. Either pattern persists through arbitrarily many consecutive shape matches, and chains of any prescribed finite length exist. | The displayed chain is confirmed: each transition has gcd 5. Generated chains of lengths 2, 3 and 6 keep gcd 1 or gcd 5 throughout. The arbitrary-length construction is supported by the recurrence, but the general persistence proof is on unread pages 15–17. |
| 21 | When the same fixed route repeats, the gcd of consecutive branching parents stays constant, even if the sister choices change. Checked for the four worked routes and both collar chains through 100 matches. | For each of the four worked routes, constructed seeds realize gcd 1 and gcd equal to the route integer. The check through 100 matches is not in the stored source. The general rule is not fully checked. |
| 22 | All four unrestricted categories remain open. The outstanding difficulty is a restriction on branching level without assuming a connection to the trunk. | Consistent with the note. Nothing here seals vine-tip, neck, collar or cross-limb in general. |
| 23 | No external verification range was used. | Consistent with the recovered checks, which are exact arithmetic on stated examples. |

## Lean

Module: `SisterLineageFactors`. 36 theorems. Pure natural numbers, no `sorry`, no `native_decide`. Build with warnings as errors succeeds. Axioms are only `propext`, `Classical.choice` and `Quot.sound`; 34 theorems depend on no axioms.

The module records the lineage steps, the shared primes, the horizon counts, the transported factors, the four route integers and their two-counts, the cross-limb residues, the opposite window sums, the repeated-row losses, the hundred-row equality, the collar-stand parents, and the collar-at-31 divisor.

## Full 17-page note

The uploaded Sister-lineages.pdf has 17 pages, and all 17 were read. The earlier guess that pages 15–17 held the arbitrary-length chain proof was wrong. The finished note inserts the shared-factor material as pages 10–12. The builder draft’s pages 10–14 are the finished note’s pages 13–17.

| Finished pages | Content |
|---|---|
| 1–9 | Same topics as builder pages 1–9. |
| 10–12 | New: shared factor of consecutive branching parents, the original collar stand, and the collar at 31. |
| 13–14 | Builder pages 10–11, opposite window exceptions. |
| 15–16 | Builder pages 12–13, repeated rows. |
| 17 | Builder page 14, shape matches and checker options. |

Differences from the builder source:

- Page 1 outline. Builder: “Pages 10–13 prove two exclusions for circular routes. Page 14 gives the checks.” Finished note: “Pages 10–12 follow common factors, 13–16 prove two more exclusions and 17 gives the checks.”
- Page 7 wording. Builder: “At its ith shoot, numbered from one”. Finished note: “Number the shoots from one.” Same rule.
- Page 17 options. Builder listed `--lineage`, `--tail`, `--route` and `--check`. The finished note adds `--collar 3`, “Build both chains of three matching collars”. The sentence “Use python sister_lineages.py followed by one of these options” became “Use python sister_lineages.py with one of these options”.
- The updated checker source is still not attached, so `--tail` and `--collar` were not rerun. Their stated jobs match the page 17 table, and the collar chains were recomputed directly.

Pages 1–9 and 13–17 agree with the earlier checks. No numerical disagreement was found.

## Claims on pages 10–12

| # | Claim | Verdict |
|---|---|---|
| 24 | With u the actual branching parent and p the proposed parent, 2^(S+e) u − 3^n p = B, and gcd(u, p) = gcd(u, B) = gcd(p, B). | Confirmed on paper. Lean: `gcd_parents_eq_gcd_route` and `gcd_proposed_eq_gcd_route`, assuming the actual parent is not divisible by 3 and the proposed parent is odd. |
| 25 | If the same fixed route repeats, the next actual parent is the previous proposed parent, so consecutive pairs keep the same common factor. | Confirmed on paper and in Lean: `common_factor_persists`. |
| 26 | Every divisor of B occurs as that common factor in finite matches, by lifting the start by 2^(e+1) 3^h k. The actual parent increases by 6 · 3^h k, and B is coprime to 6. | The parent increase was checked on the collar example. The statement that every residue modulo B occurs is consistent on paper. Not formalized. |
| 27 | Collar stand seeds 557 + 1944 j. For even j, u = 209 + 729 j and p = 371 + 1296 j, and 16u − 9p = 5. | Confirmed for even j. For odd j the formula for u fails, and the page restricts it to even j. |
| 28 | Limb 10 to 18: seed 19,997, parents 7,499 and 13,331, planted 35,549, shared factor 1. Limb 64 to 114: seed 124,973, parents 46,865 and 83,315, planted 222,173, shared factor 5. | Confirmed. |
| 29 | The planted seed is 989 + 3456 j, and 9 j′ = 16 j + 2 is equivalent to 9(7j′ + 2) = 16(7j + 2). At least k consecutive plantings fit when 9^k divides 7j + 2. Every integral next index is even. | Confirmed. Lean: `collar_step_preserves_scaled_index` and `collar_chain_length`. |
| 30 | Start congruent to 0 modulo 10 gives common factor 1; start congruent to 4 modulo 10 gives common factor 5. Chains: 6,040 → 10,738 → 19,090 → 33,938 with factor 1, and 3,124 → 5,554 → 9,874 → 17,554 with factor 5. | The displayed chains are confirmed. The modulus 10 is a sufficient choice, not an invariant: 10 → 18 changes 0 modulo 10 into 8 modulo 10, while the common factor stays 1. The invariant is the residue modulo 5: the common factor is 5 exactly when j ≡ 4 mod 5, and one collar step preserves that residue. Lean: `collar_gcd_eq_five_of_mod`, `collar_gcd_eq_one_of_mod`, `collar_step_preserves_gcd`. |
| 31 | No fixed positive index closes, because equal parents would give 7u = 5. | Consistent. For even j, 7(209 + 729 j) is larger than 5. |
| 32 | If p divides u, then d + 3^n = 2^(S+e) · (u/p). Collar at 31: route from 103, S = 11, n = 9, B = 24,707 = 31 · 797, 797 + 3^9 = 2^12 · 5, and 155 = 5 · 31. | Confirmed. The example starts at a shoot, so the stronger seed requirement is not the one being tested, as the page says. |
| 33 | If the parents coincide, their common factor equals that parent, is greater than 1 for a nontrivial closed return, and is strictly less than B, because 2^(S+e) − 3^n cannot be 1 when n ≥ 2. A prime B rules out every closing sister at that cut. | Consistent on paper. The modulo 8 obstruction was checked for small exponents and follows the stated reduction. Not formalized. |

## Pages 15–17

These pages repeat the repeated-row rule and the checks. They do not contain the arbitrary-length gcd proof.

| # | Claim | Verdict |
|---|---|---|
| 34 | If 11r ≤ 8(q − 1), replacing r of q repeated rows by another arrangement with the same totals cannot close. For 100 rows, 28 aligned copies suffice, and the inequality is equality. | Confirmed numerically: 11 · 72 = 8 · 99, and (3/2)^8 < 3^3. The written proof on pages 15–16 is consistent. Lean records the equality, the ratio bound, the divisor 2,617, the four losses, and that a positive grouped step leaves an odd loss. The full loss bound and the divisibility argument are not formalized. |
| 35 | GGR losses 23, 49, 31 and 19, and the six-row cross-limb example with 33 ≤ 40. | The four losses are confirmed. The six-row comparison 33 ≤ 40 is the threshold 11 · 3 ≤ 8 · 5, which holds. |
| 36 | Shape-match table and the identities R(P(x)) = 2G(x) + 1 and R(2y + 1) = 2R(y) + 1. | The table matches the earlier check. The two identities are consistent by direct expansion. |
| 37 | Checker options, including `--tail RGGRGGRR` and `--collar 3`. | The option list is readable. The updated script is not available, so those two options were not executed. |

## Lean

New module: `SisterLineageProofs`, 54 theorems. It does not import `SisterLineageFactors`. Pure natural numbers, no `sorry`, no `native_decide`. Build with warnings as errors succeeds. Axioms are only `propext`, `Classical.choice` and `Quot.sound`.

Formalized in general:

- Pairwise coprimality of the successive horizon factors: `pairwise_coprime_new_factors`.
- One integer tests every closing sister: `closing_sister_route_integer`, `closing_sister_divisor`, `parent_dvd_route_integer`, `no_closing_sister_of_no_divisor`. The converse reconstruction of a legal start is not formalized.
- Shared factor and its persistence: `gcd_parents_eq_gcd_route`, `gcd_proposed_eq_gcd_route`, `common_factor_persists`.
- Arbitrary-length collar chains: the gcd is 1 or 5, the residue modulo 5 is preserved, and divisibility by 9^k passes to the next index.

Still on paper: the repeated-row bound in full, the lifting that realizes every divisor, and the converse of the closing-sister test.
