# Level gaps and repeated nurse connections: results

Source: the continuation of the shared conversation, the stored checker, and the stored builder sources of the coverage note. The finished PDF is not on disk. Builder sources recover pages 1 through 5 and the inserted page about shared starting digits. The later renumbering makes that inserted page page 10 of a 19-page note, but the surrounding pages are not stored.

Module: `LevelGapProgressions.lean`. 15 theorems. Pure natural numbers, no Mathlib, no `sorry`, no `native_decide`. It builds with warnings as errors. Every theorem depends only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`, or on no axioms.

## Names

The new part proposes **span** for the connection between a nurse and its target through their first common ancestor, and keeps grafting reserved. The user accepts span.

The user then notes that tier is already used for rows in a stand, and asks whether a distinction is needed. The reply keeps tier as a grouping within a stand where one chosen property is fixed, and uses **level gap** for the signed difference of the span itself. The user accepts that: “Ok, let’s go with that.”

Also proposed, without a separate acceptance: span length, and arms for the two sides of a span.

## Verdicts

| Claim | Verdict |
|---|---|
| For blind bud 501, nurse 15 has fork 23, span length 36 and level gap −34. Nurse 27 has fork 47, span length 4 and level gap +2. Nurse 31 has fork 47, span length 2 and level gap 0. | Confirmed by recomputing the parent paths. The arm sums are in Lean. |
| Span length is the nurse arm plus the target arm. The level gap is the nurse arm minus the target arm. Even level gaps have even span length, odd level gaps have odd span length, and gap zero has equal arms. Fixing both the gap and the length determines both arms. | Consistent on paper. The relation between the sum and the difference is in Lean when the target arm is at most the nurse arm. |
| At cutoff 85, blind bud 1605 has two shortest spans of length 3, with level gaps −1 and −3. The nurses are 75 and 85, and the forks are 113 and 85. | Confirmed by enumerating old odd nurses. |
| The extension from 85 needs 29 blind buds. The tied buds 1605 and 1965 each appear twice, giving 31 shortest spans. | Confirmed by recomputing the shortest spans. |
| Bud 1437 meets the path from 71 at 911 after four steps. The nurse has taken 25 steps, total 29. Continuing reaches 61 in eleven steps from the bud. | Confirmed. |
| Every span repeats with row stride ((2^E) \cdot (3^{\max(0,\, j-i-1)})), nurse stride ((2^{F+1}) \cdot (3^{\max(0,\, i+1-j)})), and fork stride (2 \cdot (3^{\max(i+1,\, j)})). | The three displayed strides for row 5152 are confirmed. The general transfer is consistent on paper. |
| Row (5152+32768k) has nurse (5151+32768k), fork (18569+118098k), level gap +1, bud arm 9 and nurse arm 10. At cutoff 5461 the arrival, supplier and blind bud are 20,607, 30,911 and 123,645. | Confirmed for k from 0 through 2, and in Lean for every k. |
| Row (81+144k) has nurse (71+128k), fork (91+162k), level gap +3, arms 1 and 4. Row (61+216k) has nurse (71+256k), fork (137+486k), level gap +4, arms 1 and 5. | Confirmed for k from 0 through 2. |
| Whenever the middle row is required, its nurse already lies below the old cutoff, so the family is supplied under the old coverage hypothesis. | Consistent on paper, because the nurse is one below the row index. |
| A fixed maximum span length cannot suffice. | Confirmed for lengths 1 through 7 by constructing a required row whose shortest span is longer. The general obstruction is consistent on paper. |
| Every negative level gap occurs as a unique shortest span, and arbitrarily high positive level gaps can be forced. | The stored constructions pass for parameters 1 through 100. Samples of the negative construction for exponents 1 and 2 give unique shortest gaps −2 and −3. Consistent on paper in general. |
| Individual level gaps from 0 through +64 can be prescribed as unique shortest spans. The finite calculation examined 28,081,199 partial routes. | Confirmed by rerunning the stored finite certificate search through +64, which reports 28,081,199 partial routes. |
| At cutoff 1365, rows 928, 964 and 1144 are 28 modulo 36, and their unique shortest level gaps are −41, −3 and +20. | Confirmed by recomputing the shortest spans. |
| At cutoff 1365, rows 1144 and 1288 both have three factors of two in the row and two factors of three in the predecessor. Their nurses are 1055 and 331, forks 8687 and 331, arms 4 and 24, and 23 and 0, and shortest level gaps +20 and −23. Both shortest spans are unique. | Confirmed. |
| For any fixed finite collection of modular tests and prime valuations of integer polynomials in the row index, two rows can agree on every test while their shortest spans have opposite signs, with both magnitudes arbitrarily large, in every sufficiently large reach. | Consistent on paper. The displayed pair is one instance. |
| Every required blind bud can be supplied. | Not proved. The note says this remains open. |

## Pages not read

Coverage-stands.pdf is not on disk. Recovered builder sources cover pages 1 through 5, and the inserted shared-digit page, which is page 10 after renumbering.

Unread pages of the 19-page coverage note: 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18 and 19.

This share does not supply the unread pages of Blind-bud-ancestry.pdf. A command reads pages 1 and 2 there, but the output is not stored.

Unread pages of Blind-bud-ancestry.pdf remain: 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16 and 17.

## Earlier open items

The combined coverage families are still not shown to exhaust every required slot. The new part says the constructions supply particular rows in every sufficiently large reach, and that total coverage still needs every required row.

Whether every required arrival is supplied from previously established connections, and whether every required run of consecutive blind buds contains a rooted member, remain open.

The crest implication, the other ending families, the three transfer rules, the side induction, the section bound, the sinus-history surplus, the sister-lineage items, the planting-horizon items, and the missing checker options are not resolved by this share.
