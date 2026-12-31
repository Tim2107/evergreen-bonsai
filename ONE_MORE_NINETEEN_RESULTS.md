# One more factor of 19 — check of ChatGPT share 6b35fdc3

Source: messages after share 6b35f0e8, extracted to chatgpt/share_6b35fdc3_clean.md (indices 2411–2504).

## Attachments

- One-more-19.pdf, 136,123 bytes. The rendered PDF is not in the share. The builder source in the code cells has 8 pages, and all 8 can be read from it. Later edits in the source only rename a path row and reword two sentences.
  1. The green stand — One more factor of 19
  2. The calculation — Moving greens through a joint
  3. Type two and type three — Read the order from both ends
  4. Two vine-tips — A path that passes every primorial
  5. The general rule — Which prime powers can help?
  6. A complete small case — One modulus excludes all 210 orders
  7. No fixed depth — Forcing the next power of 19
  8. Longer routes and checks — Extending the exclusion
- prime_layers.py, recovered. Output: "Passed all 63 green splits, 210 grouped lists, 32587 order pairs and depths 1 to 10."

## Verdicts

| # | Claim | Verdict |
|---|---|---|
| 1 | Three vine-tip shapes G51 R25 G13 R23, G33 R25 G31 R23, G15 R25 G49 R23 have identical totals. Seed differences modulo 19 are 0, 0, 0 and modulo 361 are 0, 19, 38. | Holds. Checker --stand prints these shifts. Lean: three_splits_same_totals, split_shifts. |
| 2 | Every prime through one million, taken once, leaves all three open. Of 63 splits, 60 fail modulo 19, 2 fail modulo 361, and the last fails at 3,037,217. | Holds. The only prime factor of M = 2^178 − 3^112 up to one million is 19, twice. Counts match. 3,037,217 is prime and is the smallest odd divisor of M/361. The shift at s = 13 modulo 3,037,217 is 2,614,378. Lean: split_counts, stand_totals. |
| 3 | Page 2 formula F(x) − x ≡ 8 v^23 [1 + (v^25 − 1) u^s] − 4 modulo M, and the shifts 19 j modulo 361. | The shifts are checked by the checker for all 63 splits. The derivation was read and is consistent with those values. |
| 4 | Two different orders with the same totals: the threes in the loss difference tell how far they agree from the seed, and the twos how far from the bearer. Example losses 13,015 and 14,935, difference 1,920 = 2^7 · 3 · 5, one shared shoot at the front and four at the back. | Holds for the example. The checker compares 32,587 order pairs. Lean: order_difference. |
| 5 | Two vine-tips GPGRRRP: example path from 94,019,821 to 792,397,501, gap 698,377,680 = 18 · 8 · 3 · 5 · 7 · 11 · 13 · 17 · 19. F(x) = (2048 x − 665)/243 and F(x) − x = 95(19 x − 7)/243. | Holds. Lean: two_vine_gap, two_vine_map, two_vine_gap_formula. |
| 6 | For every finite primorial, with arbitrarily many extra twos and threes, some legal seed makes the gap divisible by that product, yet the gap always has exactly one factor of 19. | Holds for the checker's samples. 19 x − 7 is never divisible by 19 for a positive integer x. Lean: nineteen_x_minus_seven, two_vine_gap_one_nineteen. A single seed passing every primorial would have gap zero, as the page says. |
| 7 | Page 5: F(x) ≡ x modulo K exactly when M x ≡ B modulo 3^n K, solvable exactly when gcd(M, K) divides B. Rotation of labels. | Consistent with the checks. Not formalized. |
| 8 | Page 6: five grouped shoots, eleven doublings, 210 lists, M = 1805, K = 361, labels in {1, 3, …, 23}. The label table, and the only closed lists have 15 or 10 doublings, not 11. | Holds. Checker --labels matches the table. Lean: grouped_lists_210, small_denominator, label_table. |
| 9 | Page 7: for any depth k and any finite list of other prime powers, a pure green-start route with one planting passes those tests together with 19^k and fails modulo 19^(k+1). | Holds for depths 1, 2, 3, 5 and 10 in the checker: the first failing power is k + 1. The route depends on the chosen tests, as the page says. |
| 10 | Page 8: stretches with 27 greens and 24 reds, or 33 greens and 23 reds, have slope −1 modulo 361. Losses 989 and 1,711 differ by 722 = 2 · 361. | Holds. 216 + 145 = 361 and 143 + 218 = 361. Lean: inserted_stretches, list_gap. |
| 11 | First repetition of the initial pattern: type 2 at 9; types 2, 3 at 73; types 2, 3, 5 at 361; types 2, 3, 5, 7 at 7,561. | Holds. Recomputed. |
| 12 | Minimum universally sufficient pattern length for position modulo p^k is (p − 1) p^(k−1). Table: type 2 mod 8 length 4; type 3 mod 9 length 6; type 5 mod 5 length 4; type 7 mod 7 length 6; type 11 mod 11 length 10. Product 8 · 9 · 5 · 7 = 2,520. | Holds for the listed cases and for (2, 4), (3, 3), (5, 2), by exhaustive search of the minimal length. Lean: totient_lengths, superimposed_modulus. |
| 13 | Primorial and least-common-multiple table for 2 through 10. | Holds. Recomputed. |
| 14 | Maximum dimensionality: floor(log2 N) for natural numbers, floor(log3 N) for odd numbers, floor(log5 N) for non-vine odd numbers. | Holds for all N from 2 to 2,999. |
| 15 | Seven-node pattern, seed in position five: type 2 gives seed = 5 + 8 j; with type 3, seed = 5 + 72 j; the short shoot gives 3 + 48 j, always a vine. | Holds. The matching seeds are exactly 5 + 72 j, and the red image is 3 modulo 4. Lean: pattern_type_two, pattern_type_three, pattern_red_to_vine. |
| 16 | Unrestricted cycle problem remains open. | Consistent. |

## Gaps

- The general proofs on pages 3, 5 and 7 are checked through the checker and examples, not formalized in full.
- The rendered PDF is not uploaded; all 8 pages were readable from the builder source.

## Question ChatGPT asks Tim

ChatGPT asked: "When you suggested primorials, were you thinking about superimposing dimensionality patterns to uniquely identify positions on the natural number line?" Tim answered "Yes, exactly" and explained the coordinate-system view, the bound from powers of two, and that a primorial contains all dimensionality patterns up to that point. The closing message invites exploring together whether the pattern needed to identify a limb and the pattern needed to identify its planted offspring must eventually disagree. It does not ask a further direct question.

## Lean

lean_structural/OneMoreNineteen.lean imports BearerPositionProofs: 20 theorems.
Pure Nat, 0 sorry, no native_decide, 0 warnings. Axioms: only propext, Classical.choice, Quot.sound, or none.
