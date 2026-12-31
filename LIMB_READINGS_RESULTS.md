# Reading a limb from one member — check of ChatGPT share 6b364a44

Source: messages after share 6b35fdc3, extracted to chatgpt/share_6b364a44_clean.md (indices 2505–2568).

## Attachments

- Reading-a-limb.pdf, 151,765 bytes. The rendered PDF is not in the share. The builder source recovered from the code cells contains pages 1 to 5, and its footer is set to 10 pages. Pages 6 to 10 cannot be read: no code cell contains them. Later edits mention text from those pages (page 7's rational index, comparisons on a circle, the first two reds modulo seven), so those pages existed, but their content is not recoverable.
  1. The collar — Reading a limb from one member
  2. Seven positions — Start with 0 1 0 2 0 1 0
  3. Every position — The same factor travels through the limb
  4. The exact test — Two numbers and three readings
  5. Planting at a collar — The two rows a planting connects
  6–10. Not readable.
- limb_readings.py, recovered. Output: "Passed: 1023 shapes, 9217 positions, 681 matching bearer families. Verified both 112-shoot examples and the collar minimum."

## Verdicts

| # | Claim | Verdict |
|---|---|---|
| 1 | R2 G1 R1 limb, row 1: 2,501, 1,667, 1,111, 1,481, 987. Adjustments −233, −155, −103, −137, −91 give 2,268 = 2^2·3^4·7; 1,512 = 2^3·3^3·7; 1,008 = 2^4·3^2·7; 1,344 = 2^6·3·7; 896 = 2^7·7. | Holds. Recomputed. Lean: row_one_path, shifted_row_one. |
| 2 | Every shoot removes one three and adds one or two twos, and the remaining factor 7 stays the same. The remaining factor is 6 · row + 1. | Holds for rows 0, 1 and 2 in the checker output: shifted values are T, 7T and 13T. Lean: shifted_is_T_times_row, position_spacing. |
| 3 | Collar test: v2(collar − 103) = 4, v3(collar − 103) = 2, v3(collar − 94) = 2. Nine places right of 1,008 is 1,017 = 3^2 · 113. | Holds. Lean: collar_second_reading, collar_second_shift. |
| 4 | Any prescribed limb shape at any prescribed position is identified by three exact valuation readings on two shifted numbers. | Holds for all 1,023 shapes and 9,217 positions in the checker. The minimality argument is on page 4 and was read; it is not formalized. |
| 5 | Seven-slot pattern, seed in the fifth slot: s = 5 + 72 j, R(s) = 3 + 48 j. | Holds, as in the previous share. Lean: seven_slot_red. |
| 6 | Collar 1,111 plants 4,445, the seed of row 2, with the same shape. Seeds 557 + 1944 j, collars 247 + 864 j. Matching rows satisfy 9k = 16j + 2, so j = 1 + 9m, k = 2 + 16m, gap 1 + 7m. | Holds. Lean: collar_plants_row_two, planted_collar, matching_rows, matching_param, matching_gap. |
| 7 | Collar at 31: the limb from 445 starts green, and 31 plants 125, which starts red. | Holds. The limb from 445 starts with a green, and 125 = 4·31 + 1 is 2 modulo 3, so a red follows. Lean: collar_31. |
| 8 | Minimum consecutive type-7 lengths to distinguish original limbs from matching planted offspring: seed 5, first red 6, collar 4, axil 4, vine 5. Four is optimal for fixed valuation comparisons, even with different primes. | The lengths match the checker. The optimality proof is on the unreadable pages 6 to 10, so it is confirmed only by the checker's statement "Verified ... the collar minimum". |
| 9 | In the two green-start cases modulo 361, moving down the limb shortens the type-19 window to 190. | Holds in the checker: second green length 31, optimum after 5 greens, length 190; second green length 49, optimum after 1 green, length 190. |
| 10 | The unrestricted problem still needs a proof that the first matching seed never plants itself. | Consistent. |

## Gaps

- Pages 6 to 10 of Reading-a-limb.pdf are not readable from the share. They likely contain the optimality proof and the choice of position.
- The three-reading minimality and the optimality of four comparisons are not formalized.

## Question ChatGPT asks Tim

None.

## Lean

lean_structural/LimbReadings.lean imports OneMoreNineteen: 14 theorems.
Pure Nat, 0 sorry, no native_decide, 0 warnings. Axioms: only propext, Classical.choice, Quot.sound, or none.
