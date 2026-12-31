# Pedigree horizon — check of share 6b365ee1

Source: messages after share 6b365404, extracted to share_6b365ee1_clean.md (indices 2707–2809). The 27 code cells are in share_6b365ee1_src/.

## Attachments

- The-pedigree-horizon.pdf: ten illustrated pages. The builder source recovered from the code cells contains pages 1–4 only. Pages 5–10, which contain the written general proof, are not in the share.
- pedigree_horizon.py: recovered and run. The full check passed: 20,223 marked pairs, 2,023 marked triples, 25,827 starting rows, all proper windows for lengths 3 to 50, and full exclusions at 100, 250, 500 and 1,000 limbs.
- The interactive pedigree-horizon display is embedded in the share. All 17 of its views match the checker.

## Claims

| # | Claim | Verdict |
|---|---|---|
| 1 | Pedigree horizon is a better name than pedigree depth, keeping the number of backward steps distinct from the number of type-2 dimensions. | Naming choice; accepted by Tim before this continuation. |
| 2 | Each neighbouring pair among G2 R1 G1 → R2 → G2 → G2 R1 G1 is realizable: 37 → 197, 1,925 → 3,421, and 14,221 → 101,125. | Confirmed numerically and in Lean. |
| 3 | From 37, the first limb is 37, 49, 65, 43, 57. Planting at 49 gives 197, 131, 87; planting at 87 gives 349, 465. | Confirmed numerically and in Lean. |
| 4 | Across the whole family, the first long shoot of the third limb gives 8 times the corresponding node of the first limb, plus 9. If that node is a vine, the third limb ends there. | Confirmed in general by algebraic identities, formalized in Lean. The correspondence between all three residues is also in Lean. |
| 5 | G2 R1 G1 → R2 → G2 is impossible for every choice of bearer positions. | Confirmed for all natural numbers in Lean. |
| 6 | The first long shoot before planting fixes every 16th row of the R2 table; requiring the whole first limb fixes every 48th row. Planting G2 requires row 8 modulo 9. | Confirmed. The families and the incompatibility of the two row requirements are in Lean. Row 80, with earlier seed 3,277, confirms that the moves alone do not suffice. |
| 7 | The next limb profile determines the unused ending of the preceding limb: long start means vine-tip, RG means neck, R^r G with at least two initial short shoots means collar, an all-short limb needs GR^(r−1)G, and a blind bud needs a short-shoot bearer. | Confirmed by the parallel-shoot argument. The recovered checker compared every bearer position for all pairs of profiles up to five shoots. Parallel relations are in Lean. |
| 8 | For at least two initial long shoots and an all-short middle limb of at least two short shoots, the same exclusion holds for G^k R^(r−1) G → R^r → a long-start limb with at least two shoots. | Confirmed. The final contradiction is in Lean for any number of short shoots. The independent numerical check covered 35 combinations. |
| 9 | For every length of at least three, there is a circular arrangement in which every shorter consecutive sequence is realizable, every neighbouring pair has a unique bearer position, and the whole arrangement is impossible. Only one limb is entirely made of short shoots, R2. | Confirmed numerically for lengths 3 to 50; full exclusions also checked at 100, 250, 500 and 1,000 limbs. The general written proof is on missing pages 5–10 and is not in Lean. Lean proves that both kinds of step preserve the linear comparison used by the construction. |
| 10 | No fixed pedigree horizon detects every impossible sequence of complete limb profiles. | Follows from claim 9. Supported by the same finite checks. |
| 11 | If every limb contains at least one long shoot, compatible neighbouring profiles can be assembled into any prescribed finite path. | Confirmed by argument; 300 random finite paths also passed. Each next limb containing a long shoot absorbs exactly the ternary information left by the preceding limb, and the remaining conditions are binary and compatible with it. Not formalized in Lean. |
| 12 | Changing the last limb to one long shoot lets the profiles repeat, while the seed need not return. | Confirmed. The checker and the interactive display agree. The rational fixed value is 811/4015, not a positive integer. One repetition is in Lean. |

## Lean

PedigreeHorizon.lean imports PedigreeRows and has 42 theorems. It builds with warnings as errors, uses pure Nat, no Mathlib, no sorry and no native_decide. All 42 theorems use only standard axioms or none.

## Gaps

- Pages 5–10 of The-pedigree-horizon.pdf could not be read.
- The arbitrary-length construction and the converse for limbs containing long shoots are not proved in Lean.

## Uploaded PDF: pages 5–10

The uploaded file is The-pedigree-horizon.pdf, 10 pages, 149,130 bytes. It is saved as pdfs/The-pedigree-horizon.pdf with a text copy beside it. Pages 1–4 agree with the builder source read earlier. No error was found on any page.

| Page | Content | Verdict |
|---|---|---|
| 5 | A complete finite test: one ternary residue carried through the plantings, the transfer rule, and keeping the longer reading. | Correct. The comparison is sufficient because varying the earlier seed reaches every further ternary digit, and the binary conditions are independent. Checked against the recovered checker. Not formalized. |
| 6 | How long an earlier limb matters; if every full profile contains a long shoot and each consecutive pair fits, the whole finite path fits; final rows form one residue progression with spacing 2^a · 3^(h−(n+1)). | Correct. The spacing formula matched the checker on 1,191 paths. The converse follows by induction from page 5: a profile with a long shoot supplies at least as many digits as the preceding profile passes on. Not formalized. |
| 7 | For every length at least three, a circular order whose shorter consecutive parts all occur, with one bearer position per neighbouring pair, but the whole order cannot occur. Seven-limb example. | Correct. The six seeds 3,797,965, 20,255,813, 36,010,333, 455,241,733, 2,427,955,909, 12,949,098,181 follow the stated profiles and plantings. The sixth vine 17,265,464,241 plants 69,061,856,965, whose first long shoot gives the vine 92,082,475,953. Digit count 11 − 9 = 2. In Lean. |
| 8 | Construction keeping two paths side by side, with the update rules. | Correct. The update formulas preserve the linear comparison, and the division for the new offset is exact by the chosen residues. The preservation steps are in Lean. |
| 9 | Waiting for the next vine always ends; the final residue forces the contradiction. | Correct. The three updates of d = offset − multiplier + 1 are as stated; d starts at 2 and stays nonzero. A long shoot on the planted path cannot make d zero, and planting gives a value 6 modulo eight. Once both paths take short shoots, d is replaced by 2d/3, so a nonzero d strictly decreases. The postponement caused by avoiding a second GRG happens at most once in a wait. The final residue argument is correct. The update identities, the nonzero facts, the descent and the final contradiction are in Lean. The global induction that every wait ends, and the uniqueness of the bearer positions for arbitrary length, are not in Lean. |
| 10 | Every shorter consecutive part fits, including parts that wrap around; a list that passes the shape requirements around one lap can repeat any finite number of laps; the example GGRG, RR, G, GGRG repeats but has fixed value 811/4015. | Correct. The seeds 44,749, 238,661, 424,285, 2,262,853 and the route formula (4096x − 811)/81 were confirmed earlier. That the fixed value is not a natural number is in Lean. The wrapping argument is correct by page 5, since each vine-tip planting into a long start contributes only the digit that long start already requires. |

## Lean after the upload

PedigreeHorizonProofs.lean imports PedigreeHorizon and has 20 theorems. It builds with warnings as errors, uses pure Nat, no Mathlib, no sorry and no native_decide. All 20 theorems use only standard axioms or none.

Now proved in general in Lean: the parallel comparison steps, the three updates of the separation quantity, that it stays nonzero, the strict descent during a wait of short shoots on both paths, the final residue contradiction, and the generalized three-limb exclusion.

Still only checked numerically or by reading: the page 5 transfer test in full, the induction that every finite path of profiles containing a long shoot fits, the termination of every wait as a global statement, the uniqueness of bearer positions for arbitrary length, and that every shorter consecutive part, including wrapped parts, fits for every length.
