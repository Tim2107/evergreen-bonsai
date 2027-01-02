# Refinement of row progressions: results

Source: the continuation of the shared conversation. The new part has no attachments, no checker and no note pages.

Module: `RefinementResidueCounts.lean`. 6 theorems. Pure natural numbers, no Mathlib, no `sorry`, no `native_decide`. It builds with warnings as errors. Every theorem depends only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`, or on no axioms.

## Names

Tim asks: “I thought we settled on canopy and coverage tier?” The reply agrees, says the earlier wording, including in the PDF, slipped back, and proposes to stick with canopy and coverage tier. Tim answers “Good”.

So in this part Tim accepts canopy in place of coverage stand, and coverage tier in place of tier, for the coverage analysis. Span and level gap are not changed here.

## Verdicts

| Claim | Verdict |
|---|---|
| Every arithmetic progression of row indices contains an infinite subprogression that can be supplied from below. | Consistent on paper as an outline. The new part gives the idea, not a written construction, and no checker is stored. It is not independently verified here. |
| Each prescribed branching step toward the trunk consumes at least one factor of two of the spacing. Eventually the remaining spacing is odd, and a subprogression with arbitrarily many additional factors of two can be selected. Those extra factors allow a direct connection to an old nurse within the next branching step. | Consistent on paper as an outline. The same limitation applies. |
| If the original spacing contains exactly 12 factors of two, a supplied subprogression is guaranteed within at most 13 branching steps. | The count 12 + 1 = 13 is confirmed and in Lean. The guarantee itself is consistent on paper. |
| This works for arbitrary spacing, including primorials. | Consistent on paper as a stated scope. Not independently checked. |
| The nested conditions 0 modulo 2, 4, 8, 16, and so on, eventually exclude every positive integer. | Confirmed. No positive integer is divisible by every power of two. This is in Lean. |
| The nested conditions 5 modulo 2, 4, 8, 16, and so on, retain 5 forever. | Confirmed and in Lean for every exponent at least 3. The first residues are 1, 1, 5, 5. |
| Refinement can be repeated, and every remaining progression contains another supplied subprogression. Whether the actual refinement eventually excludes every positive row is open. | Consistent. The note leaves the termination step open. |
| Surviving each successive refinement might require a row to possess more dimensions than it actually has. | A proposed direction, not a proved claim. |

## Pages not read

This share supplies no pages of Blind-bud-ancestry.pdf or Coverage-stands.pdf.

Unread pages of Blind-bud-ancestry.pdf remain: 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16 and 17.

Unread pages of Coverage-stands.pdf remain: 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18 and 19.

## Earlier open items

Supplying every required blind bud remains open. The new part says every progression contains a supplied subprogression, but also says it is not yet shown that the remaining rows are eventually excluded.

The combined coverage families are still not shown to exhaust every required slot.

Whether every required arrival is supplied from previously established connections, and whether every required run of consecutive blind buds contains a rooted member, remain open.
