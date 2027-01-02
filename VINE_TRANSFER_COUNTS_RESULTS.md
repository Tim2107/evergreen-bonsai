# Vine transfer and exact limb profiles: results

Source: the continuation of the shared conversation and the stored builder sources of the vine-transfer note. The finished PDF and the two checkers are not on disk. The builder sources cover all 13 pages.

Module: `VineTransferCounts.lean`. 23 theorems. Pure natural numbers, no Mathlib, no `sorry`, no `native_decide`. It builds with warnings as errors. Every theorem depends only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`, or on no axioms.

## Verdicts

| Claim | Verdict |
|---|---|
| A blind bud planted by (b) has triple sharing a forward path with (27b+8). The triple (12b+3) goes to (18b+5) and then (27b+8). | Confirmed and in Lean. |
| One final red gives (3v=2s-1). One final green gives (3v=4s-1). | Confirmed and in Lean, whenever the shoot is legal. |
| Two or more final reds give (3v) the same connection status as (s-1). Two or more final greens give it the same status as (3s-1). The run length drops out after the second shoot. | Confirmed for red runs of length 2 through 8 and green runs of length 2 through 7, on small odd starts, by comparing forward paths. The displayed identities are consistent on paper. |
| If the final red run of length at least two starts at a seed (s=4b+1), then (s-1=4b), so (v) and (3v) both share the path of (b). | Confirmed. The example (13\to 53\to 35\to 23\to 15) is in Lean. |
| At a green-to-red joint, (m=\nu_2(v+1)-1), (v=2^{m+1}t-1) and (s=2\cdot 3^m t-1). Even (m) allows (t=12j+5), odd (m) allows (t=12j+7). | Confirmed for (m=2) through 5. The examples (89\to 59\to 39) and (377\to 251\to 167\to 111) are in Lean. |
| The open joint implication is (C(s)\Rightarrow C(s-1)). The examples are 39 leading to 89, and 117 leading to 88. | The examples are confirmed. The implication remains open. |
| The four endings partition the odd vines: 3 modulo 24 is exactly one final red, 9 is a green ending, 15 is at least two final reds, and 21 is a blind bud. | Confirmed for odd vines below 2000. |
| Proving tripling for every member of any one of those four classes would imply full coverage. The four tables have 893, 516, 8,770 and 450 rows, totalling 10,629. | The row total is confirmed and in Lean. The tables and `vine_certificates.py` are not stored, so the reductions are consistent on paper. |
| Profile tables: blind buds (21+24i), one red (3+48i), one green (9+96i), and (G_1R_2) vines (135+384i). The spacing is (24\cdot 2^W). | Confirmed. |
| In (G_1R_2), rows (i=6+16j) give (v=2439+6144j), and both (v) and (3v) reach (290+729j) after eleven shortcut steps. The first pair is 2439 and 7317. | Confirmed for (j=0) through 3. The case (j=0) is in Lean. |
| Page 8: (F^5(87+96j)=F^5(261+288j)=74+81j). | Confirmed for (j=0) through 2. The case (j=0) is in Lean. |
| Page 6 families meet after the stated number of steps on the bearer. | Confirmed for the four displayed rows. The vine and its triple can meet that path at different times, as the page says. |
| The meeting construction selects rows so that a finite block of vines and triples meets a common sister of any chosen odd number, including 1. | The displayed examples are confirmed, including (P^{25}(1)) and (v=12{,}652{,}087{,}842{,}050{,}439). The general construction is consistent on paper. |
| Every 35th row of (G_1R_2), starting at row 19, has vines (7431+13440t). After (t=1+16j), (v=20871+215040j) and its triple meet at (2477+25515j) after eleven shortcuts. | Confirmed for the displayed rows and for (j=0) through 2. The sister residues modulo 35 are confirmed and in Lean. |
| For any one profile, and any arithmetic progression of its rows, full coverage holds exactly when some fixed (B) makes every block of (B) consecutive retained rows contain a rooted vine. | Consistent on paper. If an unrooted odd number exists, the construction produces arbitrarily long unrooted blocks. The bound itself is not proved. |
| No nonconstant arithmetic progression containing 3 has one fixed time at which every member and its triple agree. | Consistent on paper. |
| General transfer remains open. | Consistent. Nothing in this share proves vine tripling for every rooted vine. |

## Pages not read

Vine-transfer.pdf is not on disk. Builder sources cover pages 1 through 13.

Unread pages: none, because every page source was recovered. The finished PDF itself was not opened.

## Earlier open items

The three transfer rules remain open. This share reduces vine tripling to any one of four ending classes, and proves it for exclusively red limbs of length at least two that start at a seed. The joint case, and the other three classes, remain open. So the trunk-connection argument is not complete.

The side induction for the smallest missing member is not mentioned.

The section bound for every (k) is not proved. The new gap bound is a different statement, about consecutive rows of one limb profile, and it is also open.

The sinus-history surplus, 5 against 1, is not mentioned.

The sister-lineage open items are not resolved: reconstruction of a legal start from the converse, a lifting that realizes every divisor, and the full repeated-row bound.

The planting-horizon items still open are the full common-divisor identity, the geometric part of the colour test, the derivation of the two-gap summands, and the whole-lap rotation.

The missing checker options `--tail`, `--collar` and `--transfers` are not supplied by this share.
