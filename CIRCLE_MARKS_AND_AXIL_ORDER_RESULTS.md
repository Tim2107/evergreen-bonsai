# Circle marks and axil order — check of share 6b377800

Source: messages after share 6b365ee1, extracted to `share_6b377800_clean.md` (indices 2810–3308). The recovered code cells are in `share_6b377800_src/`.

## Attachments and what could be read

The share does not embed the PDF files. Their builder sources are partly present in the code cells. Tool output is redacted, so text printed by `pdftotext` is not recoverable.

- Pedigrees-on-a-circle.pdf: 12 pages. Pages 9–12 are in the builder source. Pages 1–8 are not in the share.
- Colour-windows.pdf: 7 pages, from the page footer `/ 07` and the reference to page 7. Pages 1–4 are in the builder source. Pages 5–7 are not in the share.
- Sinus-histories.pdf: 11 pages. Pages 6–11 are in the builder source. Pages 1–5 are not in the share.
- Axil-order.pdf: 13 pages. Pages 1–13 are in the builder source, including the rewritten page 11.

Checkers recovered and run:

- `pedigree_on_a_circle.py --check` passed, including 21,837 written routes, the fifteen short lengths, the seed 445 example, the four families, and the count 38,270,070,750.
- The profile comparison against the earlier pedigree checker agreed on 25,597 trials, of which 813 matched and 1,403 had no travelled shoot.
- `colour_windows.py --check` passed.
- `sinus_histories.py --check` reproduces the six period bounds, the designs, and 64,770 short circular arrangements, then stops on a stale assertion: it expects the green-limit-two boundary to be 86,800,083,657,021,199, which is the upper bracketing pair, while the first remaining period is 93,034,633,584,263,162.
- `axil_bounds.py --bounds` passed, including the local gap rows.
- `axil_scan.cpp` could not be compiled because no C++ compiler is installed. A Rust port of both scans visited 3,297,609,705 leaves each time and matched every recorded row, including five shifted histories through 12 passages and none through 13.

## Claims

| # | Claim | Verdict |
|---|---|---|
| 1 | If every piece between consecutive marks satisfies the powers comparison, and the longest piece has N shoots, the difference between any two marked numbers is smaller than 2·3^(N−1). | The finishing inequalities on pages 9–12 check out, including the fifteen short lengths and 207/320 < 2/3. The earlier steps cited as pages 7 and 8 are on unread pages 1–8, so the general theorem is not fully checked. |
| 2 | Seed 445, with 17 shoots and two plantings, reaches 437 even though 2^27 > 3^17. | Confirmed. The recorded path has 17 shoots and two plantings. |
| 3 | With longest piece 17, a shared pedigree of eight doublings and a continuation of eleven shoots forces a difference of at least 90,699,264, while the span is below 86,093,442. | Confirmed numerically: 2^9·3^11 = 90,699,264 and 2·3^16 = 86,093,442. The four family constructions print this comparison. |
| 4 | All four constructions pass, including unused shoots, and positive seeds can follow the profiles for any finite number of laps. | Confirmed by the checker for lengths 13 through 100 and at 150, 200, 500 and 1,000. |
| 5 | Twos and threes require divisor 5,668,704, one extra factor of five gives 28,343,520, and two give 141,717,600, which crosses 86,093,442. | Confirmed. |
| 6 | There are 695 orders of ten greens and seven reds with the required effect modulo 25, and 114 preserve the ending. The product is 38,270,070,750. | Confirmed by two counts in the checker. |
| 7 | A sharper bound already excludes the 17-shoot example, so the second five demonstrates the combined method without establishing necessity. | Consistent with the note on page 12's source edit: the sharper estimate bounds the largest mark below 26,018. That sharper estimate itself is cited from unread page 7. |
| 8 | Additional infinite families are sealed in all four categories, while the unrestricted categories remain open. | The finite constructions and the numerical contradiction are confirmed. The general exclusion depends on claim 1. |
| 9 | A balanced circular shoot arrangement, after d recolourings and P plantings, cannot be a nontrivial positive closed return of least period N when d + 2P ≤ floor(sqrt(N)). | The window count on pages 1–4 checks out, including 268,435, 268,433, 72,057,080,789 and surplus 351,202. The closing upper bound is on unread pages 5–7, and the argument uses published bounds. Not fully checked. |
| 10 | At 72,057,431,991 shoots, 268,433 recolourings and one planting are allowed. | The arithmetic is confirmed. A later progress note says a stronger published bound already rules out this length. That published comparison was not rechecked here. |
| 11 | Some totals, including 17 shoots with 27 doublings and the 72-billion example, admit no split into two pieces that both pass the powers test. | The determinant 1 and the bracket arithmetic are confirmed by the colour-window checker. |
| 12 | Sinus-history table: unrestricted surplus 17,552 and minimum 168,919,587,247,987; green limit 6: 87,986 and 221,368,876,767,703; limit 5: 124,020 and 273,818,166,287,419; limit 4: 78,488 and 378,716,745,326,851; limit 3: 8,140 and 1,882,012,007,945,416; limit 2: surplus 5 and minimum 93,034,633,584,263,162. | All six minimum shoot counts match the checker. The surplus column matches except for green limit 2, where the checker gives permitted surplus 1, not 5. |
| 13 | Seeds 3,277 and 2,629 have sinus axils 3,067 and 3,115, difference 48 = 2^4·3. | Confirmed by walking both limbs. |
| 14 | In one direction the minimum gap is 48, and in the opposite direction it is 144. | The difference 48 is confirmed. The factor 3 between the two orientations is in the checker. The written example is on unread pages 1–5, so which direction is which was not read from the PDF. |
| 15 | Split into at least six long pieces of roughly equal length; somewhere six consecutive pieces have different beginnings. | The arithmetic checks inside the designs passed. The written argument is on page 9, which was read, and uses published bounds. |
| 16 | Two arrangements with the same colour totals: one sealed by six beginnings, one survives both new tests. | The checker's design counts passed. No numerical return is claimed. |
| 17 | 64,770 short circular arrangements were checked. | Confirmed. |
| 18 | At 137,528,045,312 shoots, at least 125,913,329 adjacent red pairs are required. One planting and no consecutive reds requires at least 168,919,587,247,987 shoots. | Confirmed by the checker. |
| 19 | GR \| GGR axil 154,747 and GGR \| GR axil 154,219 differ by −528; 123,643 and 126,571 differ by +2,928. These are the smallest possible differences in their directions. | The four axils and both differences are confirmed. Minimality follows from the residue rule, which is confirmed algebraically, together with the attainment of both values. |
| 20 | Every possible signed difference belongs to 48(61 + 72m). | Confirmed as a congruence consequence: the two residue conditions give 61 modulo 72. |
| 21 | Index = (axil + 5)/48. GR sends the index to 8·index/9. GGR sends it to (32·index − 1)/27. | Confirmed by identities and by sampling legal indices. |
| 22 | Two implementations agreed across 3,297,609,705 candidate histories. Five candidates in the stricter test reached 12 passages; none reached 13. | Confirmed by the Rust port of both scans. |
| 23 | With green limit two, surplus at most 2, 3, 4 and 5 requires about 3.78×10^29, 8.81×10^28, 2.44×10^27 and 1.55×10^26 shoots. | Confirmed exactly: 378,155,609,259,623,725,703,103,696,043; 88,137,602,400,801,597,322,430,002,552; 2,438,425,051,595,107,335,801,557,824; 154,574,280,995,644,579,711,687,565. |
| 24 | The earlier surviving construction of 93,034,633,584,263,162 shoots and zero surplus falls below the new bound, for vine-tip, neck and collar. | The numerical comparison is confirmed. The exclusion itself is computer-assisted and depends on the scan. |
| 25 | A long section has at least 56 uninterrupted GR or GGR passages. If every gap has at most 1, 2 or 3 unpaired moves, the minimum shoots are 4.64×10^18, 3.98×10^17 and 1.06×10^17, with arbitrarily many plantings overall. | Confirmed exactly: 4,640,282,259,296,926,456; 397,560,349,370,386,783; 105,503,733,438,747,088. |
| 26 | All four unrestricted categories remain open. | Consistent with the notes. |

## Lean

`CircleMarksAndAxilOrder.lean` has 71 theorems. It is pure Nat, with no Mathlib, no sorry and no native_decide. It builds with warnings as errors. Every theorem uses only standard axioms or none: 59 use none, 2 use propext, and 10 use propext, Classical.choice and Quot.sound.

The module records the span and gap numbers, the path from 445 to 437, the finishing comparison 207/320 < 2/3, the fifteen short-length ceilings, the colour-window counts, the passage maps and residue classes of the sinus index, the signed-difference residue, the period sums, and the later minimum shoot counts. The general span theorem, the colour-window exclusion, and the computer-assisted bounds are not proved outright, because they depend on unread pages, published bounds, or the finite scan.
