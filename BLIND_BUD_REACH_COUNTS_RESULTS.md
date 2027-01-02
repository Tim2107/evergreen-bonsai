# Blind buds in higher trunk reaches: results

Source: the continuation of the shared conversation and the stored builder sources and checker of the blind-bud note. The finished PDF is not on disk. The builder sources cover all 12 pages.

Module: `BlindBudReachCounts.lean`. 21 theorems. Pure natural numbers, no Mathlib, no `sorry`, no `native_decide`. It builds with warnings as errors. Every theorem depends only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`, or on no axioms.

## Verdicts

| Claim | Verdict |
|---|---|
| Blind buds are (24i+21), with bearer (6i+5) and shared member (9i+8). The identity is (3(24i+21)+1=8(9i+8)). | Confirmed and in Lean. The displayed rows 0 through 4 are in Lean. |
| Three shortcuts send a blind bud to (9i+8), and one shortcut sends its bearer there. | Confirmed for the displayed rows. |
| At row 96, the pair 2325 and 2349, and the progression (2325+3072t), (2349+3072t), both reach (62+81t) after ten shortcuts. | Confirmed for (t=0) through 2. The case (t=0) is in Lean. |
| For any positive odd (q) and block length (B), every trunk reach at least (H(B)) reaches above the reach of (q) contains a block of (B) consecutive blind buds whose paths all meet the path of (q). | The stored checker certifies widths 1 through 10, and the generic construction through width 23. The general placement theorem is consistent on paper. |
| Sufficient reach distances and added branching levels: 1 gives 11 and +4; 2 gives 16 and +12; 3 gives 21 and +14; 4 gives 22 and +14; 5 gives 24 and +15; 6 gives 31 and +15; 7 gives 54 and +15; 10 gives 96 and +15. | Confirmed by the stored checker. The added levels equal shoots plus exponent minus one, and those values are in Lean. |
| If every block of five consecutive blind buds in reach 50 contains a rooted member, every odd number through reach 26 is rooted. | The distance (50-24=26) is confirmed and in Lean. The implication is consistent on paper. The hypothesis about reach 50 is not proved. |
| 27 lies in reach 2 and has branching level 41. Five consecutive blind buds at level 56 occur in reaches 26, 27 and 30, starting at 17,989,413,309,136,917, 71,960,376,668,995,605 and 4,605,779,957,866,709,013. | Confirmed. The reach-26 block starts at row 749,558,887,880,704, and all five buds meet the path of 27. Four plantings take 27 to 6997. |
| The dynamic condition is that (r-H(B(r))) is unbounded on the reaches where the block condition is established. | Consistent on paper. |
| The appendix gives (H(B)=3^{50 B^{12}}) for (B\ge 2), and (D\le 42 B^{12}). | The elementary inequalities used in the appendix check out: ((1+\sqrt{3})/(2\sqrt{2})<31/32), the two logarithms, the sum bound, and the valuation of (3^r-1). The full bound is consistent on paper. |
| For five buds, the constructed blocks start at rows (i=6144+16384t). All five members reach (821+2187t) after 17 shortcuts. | Confirmed for (t=0) through 3. The case (t=0) is in Lean. |
| The placement theorem does not prove that the required blocks contain rooted members. | Consistent. The note says this remains open. |

## Pages not read

Blind-bud-reaches.pdf is not on disk. Builder sources cover pages 1 through 12.

Unread pages: none, because every page source was recovered. The finished PDF itself was not opened.

## Earlier open items

The green-to-red joint implication (C(s)\Rightarrow C(s-1)) is not mentioned.

The other three ending classes modulo 24 are not treated separately. The new argument works with blind buds, which are one of those classes.

The bound on consecutive unrooted rows is touched. The previous fixed bound is replaced by a size-dependent sufficient distance (H(B)), with computed values through width 10 and a conservative general bound. The placement is unconditional. It is still not proved that every required block contains a rooted blind bud, so coverage is not complete.

The three transfer rules and the trunk-connection argument remain open.

The side induction for the smallest missing member is not mentioned.

The section bound for every section is not proved.

The sinus-history surplus, 5 against 1, is not mentioned.

The sister-lineage open items, the planting-horizon items, and the missing checker options `--tail`, `--collar` and `--transfers` are not resolved by this share.
