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
