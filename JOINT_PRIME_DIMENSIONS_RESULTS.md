# Three dimensions at a joint: results for share 6b3595df

Source: ChatGPT share 6b3595df, continuing after 6b358ecd.
Extracted messages: chatgpt/share_6b3595df_clean.md (indices 2020–2173).

Attachments Three-dimensions-at-a-joint.pdf (13 pages) and joint_dimensions.py are not included as files. Recovered:
- joint_dim_checks/joint_dimensions.py, the first version from code_2096. Its --check run passes. Later options (--reds, --orders, --reverse, --join, --local) were added by patches whose content is not in the share.
- joint_dim_checks/pdf_clean.txt: pages 1–10 of the PDF.
- Pages 11–13 are not in the share. The summary recommends page 12, which addresses Tim's concern about twos and threes. The seed pair 901 and 2845 from the chat is checked below, but its page is missing.

## Verdicts

| # | Claim | Verdict |
|---|---|---|
| 1 | Six planted limbs G2R12, G6R10, G10R8, G14R6, G18R4, G22R2, with the displayed last two digits of seed, crest axil, vine and planted seed. | Reproduced exactly by --example 6. |
| 2 | The first and last crest axils differ by exactly 2^6 · 3^2 · 5 times an integer coprime to 30. Positions 1 and 4 give counts 14, 4, 0. | Recomputed. Proved: six_limb_crest_gap. The general formula (v2, v3, v5) = (6+8i, 2(L−j), v5(j−i)) is checked by the checker for several lengths. Not formalized in general. |
| 3 | None of these paths can close into a cycle, with no limit on the limb count. | Consistent with the computed gaps, which are nonzero. The general proof uses pages 3 and 4 and was not formalized. |
| 4 | Red lengths 2, 4, 6, 8, 10 give shift 20 modulo 25; swapping the first two reds gives shift 0. | Recomputed, for flat and increasing greens. Nonzero shift proved as an exclusion of return: shift_twenty_mod_twentyfive. |
| 5 | Of the 120 orders of the first five residue classes, 95 are excluded at every depth and 25 pass every power of five. Counts by weight: 20, 25, 25, 25, 25. | The 120 first orders split as 20, 25, 25, 25, 25 by weight, so 95 have nonzero shift and 25 have weight 4. The statement that the 25 pass every power of five rests on the slope argument on page 5, checked only through the checker's order tests. |
| 6 | Modulo eleven excludes 23 of those 25 when greens increase, leaving 2; reading the greens in reverse excludes all 25. | Recomputed: increasing greens leave 2 orders, (3,5,1,2,4) and (3,5,4,1,2); decreasing greens leave 0. |
| 7 | Degree matters: red lengths 2(1+i^3) over five limbs add zero modulo 25. | Confirmed. |
| 8 | Replacement of a planting by G2 R G2 R at each precision; for k = 4 the replacement is G2 R77 G2 R136. | Confirmed for k = 1..5: the replacement acts as 4x+1 modulo 5^k. |
| 9 | L = 125, vine-tip, 124 of 125 plantings replaced: 746 segments, planted seed differs by 125 modulo 625. | Confirmed: the route sends x to x + 500 modulo 625, and 500 ≡ −125. Proved that +500 cannot return: shift_500_mod_625. Neck and collar laps also excluded by the checker. |
| 10 | Seed 901 to planted seed 2845: the gap is exactly 2^3 · 3^5, and the residues modulo five differ. The same shape can agree to any finite precision in twos and threes. | Confirmed: gap 1944 = 8·243, residues 1 and 0 modulo five. Solutions with planted seed ≡ seed modulo 2^k 3^k exist for k = 1..6, and in those samples the difference modulo five stays 4. Proved: seed_pair_901_2845. |
| 11 | Planting = (Green ∘ Red^(−1))^2. | Confirmed as rational maps. Proved in Nat form: planting_as_green_inverse_red_twice. |
| 12 | Reversed pattern: sinus gaps and signed constant gaps exchange the roles of the two ends. | Confirmed by --mirror 5 and the checker's mirror tests. |
| 13 | Unrestricted cycle families remain open. | Consistent. |

## Earlier gaps

- Per-cut derivation, pairing exclusion proof, off-by-one at stands 513/514: not addressed.
- Limb-alignment pages 4–6 and Sister-seeds-and-axils pages 5–8: not supplied.

## Questions ChatGPT asks Tim

None.

## Lean

lean_structural/JointPrimeDimensions.lean imports SisterSeedDigits: 9 theorems.
Pure Nat, 0 sorry, no native_decide, 0 warnings. Axioms: only propext, Classical.choice, Quot.sound, or none.

## Uploaded 13-page PDF (Three-dimensions-at-a-joint.pdf)

The PDF has 13 pages. The recovered share text numbered its sections 1 to 10. The mapping is:

| PDF page | Heading | Recovered share |
|---|---|---|
| 1 | A planted path | section 1 |
| 2 | Crest axils | section 2 |
| 3 | The first five | section 3 |
| 4 | Proof | section 4 |
| 5 | Branching orders | section 5 |
| 6 | Modulo eleven | new |
| 7 | From many limbs to one | new |
| 8 | Beyond permutations | section 6 |
| 9 | Moving between cases | section 7 |
| 10 | Bearer positions | section 8 |
| 11 | A reversed pattern | section 9 (earlier called page 9) |
| 12 | Independence | new |
| 13 | Reproduction | section 10 (earlier called page 10) |

Other changes: page 1 box now points to pages 5 to 7 for the effect of changing the order of lengths. Page 2 now says pages 3, 4 and 13 give the proof for fives. Page 13 adds checker calls for the swap modulo 25 and 11, the pure shape from page 7, and the path from 901 to 2845, and says the tests walk 480 legal paths.

### Verdicts

| Page | Claim | Verdict |
|---|---|---|
| 6 | Modulo eleven, the shifts of the five rows, for increasing and decreasing greens; 4/3, 4/9 and 4 have order five modulo eleven. | Holds. Table reproduced for all five rows in both directions. |
| 7 | Planting can be replaced by R(2N−1) G1 R(2N−1) G1 modulo 55N; R(2N) and G(4N) are the identity there. Pure example with decreasing greens, reds 6, 10, 2, 4, 8, N = 5: 18 segments, adds 6 modulo eleven. | Holds for N = 5, 25, 125, 625. The 18-segment route adds 6 modulo eleven, 0 modulo 25 and 50 modulo 275. |
| 11 | Sinus formula x_i = (23 + 456 · 32^i · 27^(n−i)) / 5 and recurrence x_(i+1) = (32 x_i − 23) / 27. The B_j difference and the table of twos, threes and fives for sinus gaps and signed constant gaps. | Holds for n = 1, 5, 25, 125, and the mirror checks pass. The recurrence is proved in Lean: sinus_formula_step. |
| 12 | G2 R2 planted at its vine: map (256 s − 211) / 81, seeds 901 + 1944 j, planted seeds 2845 + 6144 j, row 81 m plants row 1 + 256 m. For any a ≥ 3, b ≥ 1 there are seeds with T(s) ≡ s modulo 2^a 3^b, yet T(s) − s ≡ −1 modulo five. | Holds. Checked for a = 3..8, b = 1..5: the difference is divisible by 2^a 3^b and is 4 modulo five. Lean: g2r2_planting_map, seed_table_g2r2, seed_table_gap, planted_minus_seed_mod_five, landing_relation, row_lands_on_row, type_five_separates. |
| 13 | With d = j − i and Q = 5^v5(d), s_j − s_i ≡ −d modulo 5Q, the extra 4d greens act as the identity modulo 25Q, and y_j − y_i ≡ d modulo 5Q. | Holds for n = 6, 10, 25. Two greens have slope 4 ≡ −1 modulo five. |

### Does page 12 show constraints that powers of 2 and 3 alone cannot give?

Yes, for this example. The seeds can be chosen so that the planted seed agrees with the seed modulo arbitrarily large powers of 2 and of 3, so no congruence built only from twos and threes separates them. The same difference is always 4 modulo five, so the type-five residue does separate them. This is an exclusion coming from fives that the twos and threes do not supply. It is shown for this family, not as a general theorem about every stand.

## Lean added

lean_structural/JointIndependence.lean imports JointPrimeDimensions: 8 theorems. Pure Nat, 0 sorry, no native_decide, 0 warnings, standard axioms only.
