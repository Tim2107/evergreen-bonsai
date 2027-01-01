# Lineage transfers and the slot subdivision: results

Source: the continuation of the shared conversation and the stored builder sources of the lineage-transfer note. The finished PDF is now on disk and all 9 pages were read. The checker is still not on disk.

Module: `LineageTransferCounts.lean`. 36 theorems. Pure natural numbers, no Mathlib, no `sorry`, no `native_decide`. It builds with warnings as errors. Every theorem depends only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`, or on no axioms.

## Verdicts

| Claim | Verdict |
|---|---|
| Number the odd slots of a trunk reach from zero. Planting takes slot (i) to slot (4i) in the next reach. | Confirmed and in Lean: (4(A_k+2i)+1=A_{k+1}+2(4i)). |
| Between consecutive planted sisters the four positions are seed, red, green, red, with members (4x+1), (4x+3), (4x+5) and (4x+7). | Confirmed for every odd (x) up to 4999, and the displayed reach-1 row 5, 7, 9, 11, 13, 15, 17, 19 is in Lean. |
| The seed (4x+1) has the same branching parent as (x). The green slot (4x+5) has the smaller branching parent (3x+4). Both red slots can have a larger parent. | Confirmed. The green-parent identity is in Lean for odd (x). In the checked range every red slot had a larger parent. |
| The subdivision lists every odd slot. It does not by itself give a path from an old member to each new slot. | Confirmed as a description of the four residues. |
| Around each planted seed there are two adjacent red slots. A smallest missing member would force a failure on one prescribed side, and that side follows the seed's remainder modulo three. | The two adjacent red slots are confirmed. The prescribed-side argument is not written in the saved text, so it is consistent on paper only. |
| It would suffice to prove that whenever an odd member is connected to the trunk, adding one dimension of type 3 preserves that connection. | Consistent on paper. The reduction is not written out, and the preservation claim is stated as open. |
| The blind-bud case drops out, leaving two reductions: scaled planting, and tripling a connected green shoot. | Consistent on paper. The saved text does not contain the elimination. |
| Vine tripling: a rooted odd vine (v) gives a rooted (3v). Green tripling: a rooted odd (w\equiv 1\pmod 8) gives a rooted (3w). Scaled planting: a rooted odd vine (v) gives a rooted (4v+3). Each would imply global coverage, and global coverage implies each. All three remain open. | The three statements and their openness are consistent on paper. The reductions themselves are on unread pages, so the claim that each one is sufficient is not checked here. |
| With (x=6j+1), the green child is (w=8j+1), and (3w=4x-1), the left neighbour of the seed (4x+1). The case (w=1) asks for 3, which comes from 5. | Confirmed and in Lean for the formulas. The parent of 3 is 5. |
| With (v=3u), scaled planting moves (3u) to (3(4u+1)=4(3u)+3), the right neighbour of the seed (P(v)). The vine 3 gives 15, 63 and 255. | Confirmed and in Lean. |
| (535\to 2141\to 1427\to 951) and (535\to 713\to 2853=3\cdot 951). | Confirmed and in Lean. |
| If (b) plants a complete two-red limb ending at (v), then (3v) has branching parent (b), the vine is ((16b-1)/9), and planting the green shoot gives ((16b-1)/3=3\cdot\mathrm{vine}). The resulting seed is a blind bud. | Confirmed for all 55 such limbs with bearer below 3000. The identity ((16b-1)/3=3(16b-1)/9) is in Lean whenever 9 divides (16b-1). The example has branching parent 535 for 2853. |
| Page 3: induct on the odd members. An odd target above 1 that is 1 modulo 4 has branching parent at most one quarter of three times the target plus one, which is below the target. The four rows (8j+7\to 12j+11), (6j+1\to 24j+3), (6j+3\to 24j+15) and (6j+3\to 12j+7) cover the rest, and each starts from a smaller odd. | Confirmed. The four target forms partition the odds that are 3 modulo 4, with no overlap. The inequalities and the parent bound are in Lean. The first row takes the branching parent of (8j+7), which is (12j+11), and that identity is in Lean. |
| Last row of page 3: the right neighbour gives the vine (24j+15). The left neighbour rule implies vine tripling, giving (72j+45=P(18j+11)) and (R(18j+11)=12j+7). | The displayed identities are confirmed and in Lean. The implication from the left neighbour rule to vine tripling is referred to page 6, which was not stored. |
| The seven-row reduction assumes only vine tripling. The first row handles residues 11, 23 and 35 modulo 36, and the other six handle 3, 7, 15, 19, 27 and 31. | The nine residues are exactly the residues that are 3 modulo 4, confirmed. The seven routes themselves are not stored, so the reduction is consistent on paper. |
| Worked row from (24j+5) to (36j+7): (72j+15) becomes (216j+45), undoing the planting gives (54j+11), and the final red shoot gives (36j+7). The script checks 37 uses of vine tripling. | The last two steps are confirmed and in Lean. The count of 37 uses cannot be checked, because the route table and the checker are not stored. |
| The separate proof for planting at scale three covers 58 arithmetic progressions, using formulas for entire progressions. | Not checked. Neither the 58 progressions nor the checker is stored. Consistent on paper only as a reported check. |
| For the green vines (2\cdot 4^h+1), the first (h) members of the vine's parent path and of its triple's parent path are disjoint. | Confirmed for (h=2) through 8. The cases (h=2) and (h=3) are in Lean. These vines are rooted in that range. |
| Page 8 construction: plant 1 exactly (n=2\cdot 3^h) times, write (w-1=3^h s), with (s\equiv 2\pmod 3) and exactly two factors of two, and (s=4(4^{2\cdot 3^h}-1)/3^{h+1}). Then (h) green shoots give the rooted vine (v=1+4^h s), which is 9 modulo 24. | Confirmed for (h=2) through 7. This witness is not the family (2\cdot 4^h+1). |
| After subtracting one, the first path has even type-2 counts from (2h+2) down to 4. The other path starts with counts 1 and 2, the next step divides by sixteen, and later steps divide by four, giving odd counts. The counts cannot match, so no uniform bound on direct meetings follows. | The counts are confirmed for (h=2) through 7. The conclusion that a fixed horizon cannot force a direct meeting is consistent on paper, and it does not rule out an adaptive horizon. |

## Pages read later

All 9 pages of Lineage-transfers.pdf were read. Pages 1 through 5 and page 8 agree with the earlier checks. No difference was found in the slot table, the three rules, the page 3 rows, the worked row, or the horizon construction.

| Page | Verdict |
|---|---|
| 4. Seven routes, assuming only vine tripling. | Confirmed. Each route starts earlier, ends at the stated target, and every operation is legal on the whole progression. The seven routes use vine tripling 37 times and contain 145 operations. Both counts are in the new module. |
| 6. Green tripling implies vine tripling, by \(v\to 6v+1\to 3v\). The intermediate members are \(4v+1\), \(16v+3\), \(24v+5\), \(6v+1\), \(8v+1\), \(32v+3\), \(48v+5\), \(12v+1\) and \(3v\). | Confirmed and in the new module. Since vine tripling is sufficient by page 4, green tripling is sufficient. |
| 7. Bearers \(49+54j\) plant complete two-red limbs ending at \(87+96j\), and the other route ends at \(261+288j\). | Confirmed. This family satisfies vine tripling, but it does not give the rule for every rooted vine. |
| 9. Four conditional tables: both neighbours, 4 rows, period 24, 15 operations; vine tripling, 7 rows, period 36, 145 operations; left neighbour, 8 rows, period 72, 148 operations; right neighbour, 58 rows, period 3,888, 796 operations. | The vine table is confirmed from page 4. The both-neighbours table is not printed; page 3 has four rows, but its 15 operations were not recounted. The eight green rows and the 58 planting rows are not printed, and the checker is not on disk, so those two tables are consistent on paper only. |

The prescribed-side rule is not stated in this note. From the neighbour positions, a planted seed that is 2 modulo 3 has a vine on its left, and a planted seed that is 1 modulo 3 has a vine on its right. A seed that is 0 modulo 3 is a blind bud, and neither neighbour is a vine. Those residue facts are confirmed and in the new module. The induction claim that a smallest missing member fails on that side is still consistent on paper only.

Unread pages: none.

## Earlier open items

The request that sufficiently many slots are connected to the trunk is the subject of this continuation. The slot subdivision is confirmed. It does not prove that enough slots are connected. The three transfer rules remain open, and the note says the general transfer is still open.

The sinus-history surplus, 5 against 1, is not mentioned.

The sister-lineage open items are not resolved: reconstruction of a legal start from the converse, a lifting that realizes every divisor, and the full repeated-row bound.

The planting-horizon items still open are the full common-divisor identity, the geometric part of the colour test, the derivation of the two-gap summands, and the whole-lap rotation.

The section-level item still open is a sufficient bound for every section.

The missing checker options `--tail`, `--collar` and `--transfers` are not supplied by this share.
