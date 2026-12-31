# Sister seeds and axils: results for share 6b358ecd

Source: ChatGPT share 6b358ecd, continuing after 6b3587e7.
Extracted messages: chatgpt/share_6b358ecd_clean.md (indices 1928–2019).

Attachments Sister-seeds-and-axils.pdf and axil_digits.py are not included as files. Recovered:
- axil_checks/axil_digits.py, from code_1998 and code_2001. Its --check run passes.
- axil_checks/pdf.txt: pages 1–4 of Sister-seeds-and-axils.pdf.
- Pages 5–8, which the summary says contain the exclusions and the generalization, are not in the share.
- This share does not contain Limb-alignment pages 4–6 or Segment-exclusions pages 5–10.

Terminology: crest, sinus, axil, segment sprout, base, knot.

## Verdicts

| # | Claim | Verdict |
|---|---|---|
| 1 | Tim: the last digit of each sister seed follows a strict pattern of period at most 2. Two plantings give 16x+5, and the difference 5(3x+1) is a multiple of ten for odd nodes. | Confirmed. Proved: planting_twice, sister_gap_dvd_ten, planting_digit_period_two. |
| 2 | Last-digit rules modulo ten: planting sends x to 6−x (swaps 1↔5, 7↔9, fixes 3); two greens send x to 2−x (swaps 3↔9, 5↔7, fixes 1); one red sends x to 8−x (swaps 1↔7, 3↔5, fixes 9). Each has period two or one. | Confirmed for odd nodes, and for legal shoots. Proved: planting_last_digit, red_last_digit, two_greens_last_digit, the period theorems, fixed_endings, digit_exchanges. |
| 3 | On a limb with repeated G2 R1, successive sinus axils add 6 to the last digit and successive crest axils subtract 6. The smaller example has sinus endings 5, 1, 7, 3, 9, 5. | Confirmed on the constructed limbs and on the smaller example (seed 174339229). Proved: sinus_step, sinus_step_adds_six, sinus_endings_example. |
| 4 | The limb R1 (G2 R1)^25 G1 has 25 sinus axils and 25 crest axils whose last two digits are all 50 odd endings exactly once. | Confirmed by --board. Seed 83210896559187334607572770190260226805. |
| 5 | v5(x_{i+d} − x_i) = v5(d) for either axil sequence inside the repeated structure. | Confirmed for the constructed limbs with 1, 5, 25 and 125 repetitions, by the checker's own test. Not formalized. |
| 6 | Pure candidates G2R1G2R1G2 (vine-tip), R1G2R1G1 (neck), R3G2R1G1R2 (collar): planting shifts the starting digit, so none can self-graft. Shifts +6, +2, +2 modulo ten. | Confirmed. Modulo five the shifts are +1, +2, +2, all nonzero. Proved: pure_candidate_shifts, shift_nonzero_no_return. |
| 7 | Page 4 first row: (G R)^n G followed by planting gives x + 6n − 4 modulo ten, and returns only if n ≡ 4 modulo 5. | Wrong as written. The computed shift is x + 6n + 4, and the return happens when n ≡ 1 modulo 5. The second row, x − 6n − 2 with n ≡ 3, is correct. The three displayed examples are still excluded, because their shifts are nonzero either way. Proved: first_row_shift_correction. |
| 8 | A fixed odd residue class modulo a product of powers of two and three still contains all five residues modulo five. | Confirmed. Proved: class_meets_every_five_residue. |
| 9 | Position rule: in the family with distinguished red length 7, all placements pass modulo 5, and modulo 25 only positions 5, 10, 15, … survive. Applies to stands with 513 segments (n = 256). | Confirmed for n = 6, 31, 256. |
| 10 | 583-segment family: 292 greens of length 2 + 12500m, 290 ordinary reds of length 1 + 31250m, one distinguished red of length 4457 + 31250m. Remaining positions / ordered pairs: 291/84681, 59/16937, 11/3385, 2/678, 0/128, 0/28, 0/0 for moduli 5 through 78125. | Reproduced exactly by --family 291 4457 --depth 7. The two surviving positions modulo 625 are 96 and 221. |
| 11 | Moving the distinguished red by five positions adds one factor of five to the difference of the two planting constants; moving by 25 adds two. | Confirmed for n = 6491, b = 7, modulo 5^8: v5(offset difference) = 1 + v5(position difference). |
| 12 | Construction for any chosen number of red segments and any finite cap on plantings. | The checker builds such families (for example n = 6, cap 10, modulus 5^31) and its construction checks pass. The written proof is on the missing pages 5–8, so the general claim is not checked from its proof. |
| 13 | All four general cycle categories remain open. | Consistent. |

## Earlier gaps

- Deriving the per-cut cases from arbitrary limb lists: not addressed.
- Pairing exclusion proof: not supplied.
- Off-by-one at stands 513/514: not addressed. The mention of 513 segments here is a different family.
- Limb-alignment pages 4–6: not supplied.

## Questions ChatGPT asks Tim

None. The closing message proposes investigating the three dimensionality patterns at the joints.

## Lean

lean_structural/SisterSeedDigits.lean imports LimbAlignmentGaps: 18 theorems.
Pure Nat, 0 sorry, no native_decide, 0 warnings. Axioms: only propext, Classical.choice, Quot.sound, or none.

## Uploaded 8-page PDF (Sister-seeds-and-axils.pdf)

### Page 4 re-check

The final PDF does not have the earlier error. Its first row reads x + 6n + 4 with return n ≡ 1 modulo five, and the second row reads x − 6n − 2 with return n ≡ 3 modulo five. The earlier recovered share text had x + 6n − 4. The final PDF is correct: 6n + 4 is 0 modulo five exactly when n ≡ 1 modulo five, and 6n + 2 is 0 modulo five exactly when n ≡ 3 modulo five. Lean: first_row_return_condition, second_row_return_condition.

### Verdicts for pages 5 to 8

| Page | Claim | Verdict |
|---|---|---|
| 5 | Family with 292 greens of length 2 + 12,500u, 290 ordinary reds of length 1 + 31,250v, one distinguished red of length 4,457 + 31,250w. Surviving positions / ordered pairs: 291/84,681, 59/16,937, 11/3,385, 2/678, 0/128, 0/28, 0/0. Single positions 1, 6, 11, …; 21, 46, 71, …; 96, 221. | Holds. --family 291 4457 --depth 7 reproduces every column. The one-limb family is empty from modulus 3,125, the two-limb family from 78,125. |
| 6 | T_j(x) − T_i(x) = h · 28(q − 1)/5 · (a^(n−j) − a^(n−i)); for b ≡ 7 modulo ten, v5(T_j − T_i) = 1 + v5(j − i). 12,500 greens and 31,250 reds act as the identity modulo 5^7. | Holds. The distance formula and the valuation matched for n = 12, b = 7, all pairs. v5(q − 1) = 1 for b = 7, 17, 27, 37, 4457. Both length steps are the identity modulo 5^7. Lean: block_F, block_H, four_greens_fix_one, two_reds_fix_minus_one, length_steps. |
| 7 | Common multiplier is 1 modulo 5^7. F ≡ 16x + 1, H ≡ 9 − 4x, F^25 ≡ x modulo 25; H after six blocks F is 11x + 10. Smaller rule: for n ≡ 6 modulo 25 the return is x − 10j modulo 25, so only positions that are multiples of 5 survive. Route check: a return needs gcd(A − 1, 5^k) to divide B. | Holds. Multiplier 1, the three congruences, and the return x − 10j for n = 6, 31, 56, 256 all confirmed. Lean: block_F_mod_twentyfive, block_H_mod_twentyfive, smaller_rule_position, route_return_divides (the necessity direction, for any modulus). |
| 8 | Planting-cap construction. C_j = 26 + 28/5 ((27/32)^j − 64/9 (32/27)^(n−j)) is negative, |C_j| < 40 (32/27)^n, and D C_j is integral for D = 9 · 32^n 27^n. Choose k with 5^k > 40 M · 9 · 32^(2n), match q* by a power of 4/9, and use a distinguished red of length 1 + 2t. | Holds where checked. C_j negative, bounded and integral after multiplying by D for n = 1, 2, 6, 16. The checker builds n = 6, cap 10 with modulus 5^31, and --check passes, including the construction checks. The step that the powers of 4/9 fill the residues 1 modulo five, and the general argument for every n and M, were checked through the checker, not proved in Lean. The page itself says these arguments have not been formalized in Lean. |

The planting-cap construction is present on page 8, so that earlier gap is closed at the level of the written argument and the checker.

## Lean added

lean_structural/SisterSeedFamily.lean imports SisterSeedDigits: 12 theorems. Pure Nat, 0 sorry, no native_decide, 0 warnings, standard axioms only.
