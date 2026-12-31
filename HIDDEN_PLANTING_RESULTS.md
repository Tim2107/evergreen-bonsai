# The hidden planting — check of ChatGPT share 6b35e9da

Source: messages after share 6b3595df, extracted to chatgpt/share_6b35e9da_clean.md (indices 2174–2262).

## Attachments

- The-hidden-planting.pdf. The rendered PDF is not in the share. Its builder source is in the code cells, and it has 6 pages (six page breaks). All 6 pages can be read from that source. One later cell is only the command `apply_patch`, with no patch content, so a final wording change after the builder cannot be ruled out.
- hidden_planting.py, recovered from its code cell. Its checks pass: "All checks passed. Additional qualifying open paths: 17".

Pages:
1. A collar at 31 — The hidden planting
2. The arithmetic — How each stretch finds its start
3. Choosing a position — Choosing the cut from the colours
4. The general result — Why the majority must agree
5. A whole family — An exclusion from 180 colours
6. Bounds and checks — Reproducing the calculation

## Verdicts

| # | Claim | Verdict |
|---|---|---|
| 1 | Strategy: focus on sealing the pure limbs, treating vine-tip, neck and collar together, starting from the green-start case. | A recommendation, not a mathematical claim. |
| 2 | After erasing the planting marks of a pure cycle, at most one position can restore the planting and give a positive cycle. | Follows from the majority argument if the length and size conditions hold. The size conditions use the published bounds of Bařina and of Simons and de Weger, which are not reproved here. |
| 3 | Collar example: path 103, 137, 91, 121, 161, 107, 71, 47, 31, 125, 83, 55, 73, 97, 129. Stretches GRGG, RRRRR, RGGG predict 103, 155, 103. | Holds. Recomputed by the checker and step by step. Lean: collar_path_through_31, middle_stretch_prediction, last_stretch_prediction. |
| 4 | At 31 the untravelled continuation is one green to 41 and one red to the vine 27. | Holds. Lean: collar_continuation. |
| 5 | Reading nine odd steps back from 83 passes through 125, 47, 71, 107, 161, 121, 91, 137, 103, and 3·125 + 1 = 2^3·47 recovers the red and the planting. | Holds. Lean: read_back_recovers_planting, last_stretch_prediction. |
| 6 | Five reds alone need first odd input 485; undoing four steps gives 155. | Holds. Lean: middle_stretch_prediction. |
| 7 | Score rule: add N − g per green, subtract g per red; a minimum gap locates the starting cut without planting marks. | The score returns to zero after a full lap, since g(N − g) − (N − g)g = 0. The bound on page 3 was checked as stated arithmetic, not derived in Lean. |
| 8 | Stretch lengths s = ceil((18m + 0.416 t)/1.584); after 2m + 1 stretches the total is below 44m·1.263^(2m+1), which is below 2^(m−1) at m = 37, and the bound grows by less than 2 when m increases by one. | Holds numerically at m = 37, 38 and 50. (38/37)·1.263^2 ≈ 1.638 < 2. |
| 9 | With up to K plantings, 2K + 1 stretches, at least K + 1 predict the same starting node. Table: 3 for each pure type, 5 for two plantings, 7 for three, 2k + 1 for k plantings. The proof covers K up to ceil(log2 N). | The counting step holds: at most K stretches contain a planting. Lean: majority_count. The schedule for two plantings gives lengths 421, 532, 671, 847, 1070. The uniqueness of the placement depends on the size bounds. |
| 10 | Page 5: N = 72,057,431,991, A = 114,208,327,604, 42,150,895,611 greens. Prefix of the 21-shoot motif, stretches 47, 59, 74, predictions 6,145,053,677,657,751,819,727; 8,400,009,323,471,261,474,335; 7,902,717,078,131,289,387,427. All lie between 2^71 and 2^74, are 3 modulo 4 and 1 modulo 3, and no two agree. | Holds. Recomputed. The prefix never drops below the starting score. Lean: example_greens, one_hundred_eighty_colours. |
| 11 | E = A ln 2 − N ln 3 > 5.51·10^−12, hence 4(U + N) < 2^74. | Holds with the rational logarithm bounds of the checker: E > 5.51089·10^−12 and the size bound is about 1.743·10^22 < 2^74. |
| 12 | Neighbour fractions 103,768,467,013/65,470,613,321 and 10,439,860,591/6,586,818,670; cross-products differ by 1; denominators sum to N and numerators to A. | Holds. Lean: neighbour_determinant, neighbour_sums. |
| 13 | Planting changes a bearer's remainder modulo three by one. The next green needs remainder 1 modulo three and the next red needs 2, so at most one of w and 4w + 1 fits the next colour. | Holds. Lean: green_needs_one_mod_three, red_needs_two_mod_three, planting_changes_remainder_mod_three, at_most_one_fits_next_colour. |
| 14 | The checker tests 60 additional open paths with one planting and nine with two; the run reports 17 additional qualifying open paths. | The run reports 17. The split 60 and 9 is stated on page 6 and was not separated by the checker output. |
| 15 | We still need an impossibility argument; uniqueness of the placement is not a seal. | Consistent. |

## Gaps

- The general uniqueness statement depends on published numerical bounds (Bařina's verification below 2^71, and Simons and de Weger's bound U < 500 N^14.3). These are inputs, not proved here.
- The rendered PDF is not in the share; the pages were read from the builder source.
- Lean covers the examples, the remainder rule, the counting step and the neighbour arithmetic. It does not cover the size bounds or the score argument.

## Question ChatGPT asks Tim

None. Tim asked whether to exclude all open types at once or seal one pure limb completely. ChatGPT answered that it would focus on sealing the pure limbs, treating all three scion positions together, and keep the green-start case as the experimental starting point. It ends by saying how close we are to succeeding remains open.

## Lean

lean_structural/HiddenPlanting.lean imports JointIndependence and SisterSeedFamily: 15 theorems.
Pure Nat, 0 sorry, no native_decide, 0 warnings. Axioms: only propext, Classical.choice, Quot.sound, or none.
