# Two-exception windows — check of share 6b3786d6

Source: messages after share 6b377800, extracted to `share_6b3786d6_clean.md` (indices 3309–3472). The recovered code cells are in `share_6b3786d6_src/`.

## Attachments and what could be read

The share does not embed the PDF. The builder source recovered from the code cells contains pages 1–4 only. Page 1 says the note has 12 pages: pages 2–7 give the proof and two infinite families, and pages 8–11 give a separate test for rearrangements of GR and GGR. Tool output is redacted, so text printed by `pdftotext` is not recoverable.

- Two-exceptions.pdf: 12 pages. Pages 1–4 are readable. Pages 5–12 are not in the share.
- structural_windows.py: recovered, including the later row-test addition and the reverse-order fix. `--deep` passed. The row example was excluded by the implemented row test.

The new part does not revisit the sinus-history surplus for green limit 2. The earlier discrepancy, message 5 against checker 1, is unchanged.

## Claims

| # | Claim | Verdict |
|---|---|---|
| 1 | The collar travelled shoots R2 G2 R1 G2 R1 G2 R3, with planting attached to the last red, have window sums of width 3 equal to 4 at starts 1 and 10, and 5 elsewhere. | Confirmed. |
| 2 | A nontrivial positive closed return of least period, with at least three shoots, cannot have a window width shorter than the lap for which every window has the same doubling count except two, both exceptions one more or both one fewer. | The cancellation setup on pages 3–4 is consistent with the grouped-step identity, and the sign counts match the checker through modulus 1,200. The rest of the proof is on unread pages 5–7. Not fully checked. |
| 3 | There is no upper limit on segments, shoots or plantings, and the argument includes coprime shoot and doubling counts. It needs no external verification range. | Stated on page 1. The unread proof pages are where this scope is established. |
| 4 | The modulus is 2^doublings − 3^shoots. Each position has a modular weight, and closure forces the weights to sum to zero. | The grouped identity 3(4z+1)+1 = 4(3z+1) is confirmed and in Lean. The telescoping sum is on page 3, which was read, and is consistent. |
| 5 | Sliding the window leaves the two exceptional weights summing to zero modulo that denominator. | Read on page 3. The algebra is consistent. Not formalized in full. |
| 6 | For coprime totals, the two weights cannot be negatives because of permutation signs. For the remaining case, opposite positions give the contradiction. | The sign table on page 4 matches direct counts. The opposite-position case is on unread pages. |
| 7 | The two-exception collar family, the two-exception neck family, and any other closed return satisfying the two-exception condition are sealed. | Supported by the checker for the collar family at odd lengths 3 through 120 and the neck family in the same range, plus the two large parameter checks. The general proof is only partly readable. |
| 8 | Certain arbitrarily long rearrangements involving all three bearer types are sealed. | This is the second theorem, on unread pages 8–11. The checker’s row test excludes the displayed layout and the planting replacements. Not fully checked. |
| 9 | Unrestricted vine-tip, neck, collar and cross-limb families remain open. | Consistent with the note. |
| 10 | Collar: original seed 271,687,462,187,813, bearer 89,343,549,691,951, planted seed 357,374,198,767,805. The unused ending is GR, and the vine is 79,416,488,615,067. | Confirmed by walking the limb. Both limbs have the full shape RRGGRGGRGGRRRGR. |
| 11 | Neck: original seed 686,578,512,985,445, bearer 301,038,852,993,703, planted seed 1,204,155,411,974,813. The unused ending is G, and the vine is 401,385,137,324,937. Windows of width 6 give 9 at starts 1 and 8, and 10 elsewhere. | Confirmed. Both limbs have the full shape RGRGRGGGRGRGRRG. |
| 12 | The theorem excludes every self-graft of those respective shapes, including the other rows in their stands with those lengths. | Follows from claim 2 if that theorem holds for every length. The two examples themselves satisfy the window condition. |
| 13 | With two passages visible on each side, distinct sinus indices are at least 205 apart. A third passage leaves that minimum unchanged. A fourth raises it to 13,997. The two paths need not share colours. | Confirmed by an independent enumeration of the residue pairs for one through four passages: 11, 205, 205, 13,997. |
| 14 | There is an all-length order argument when two or more rows can be aligned with equal shoot and doubling counts. Coprime totals remain the difficult case for that argument. | The row test is implemented and passed its examples. The written argument is on unread pages 8–11. |
| 15 | The neck construction also works at 93,034,633,584,263,162 shoots. | Confirmed as the large neck parameters in the checker: 2·46,517,316,792,131,581 = 93,034,633,584,263,162, with doublings 147,456,405,499,390,203. |
| 16 | The first theorem has a hand proof. The stronger versions of the second theorem include finite residue calculations. Neither has been checked in Lean. | Consistent with the readable pages and the checker. |

## Lean

`TwoExceptionWindows.lean` has 36 theorems. It is pure Nat, with no Mathlib, no sorry and no native_decide. It builds with warnings as errors. Every theorem uses only standard axioms or none: 26 use none, 1 uses propext, 4 use propext and Classical.choice, and 5 use propext, Classical.choice and Quot.sound.

The module records the collar and neck window sums, the seed, bearer, planting and vine arithmetic, the large family parameters, the spacing numbers, the grouped planting identities, the denominator residue 5 modulo 8 for odd shoot counts, and small sign counts. The general two-exception theorem and the row theorem are not proved outright.
