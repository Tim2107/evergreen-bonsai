# Sections and branching levels: results

Source: the continuation of the shared conversation, and the stored checker `section_levels.py`. The note Sections-and-levels.pdf is now on disk and all 10 pages were read.

Module: `SectionLevelCounts.lean`. 30 theorems. Pure natural numbers, no Mathlib, no `sorry`, no `native_decide`. It builds with warnings as errors. All 30 theorems depend on no axioms.

## Verdicts

| Claim | Verdict |
|---|---|
| Every original route in the green-transfer family has exactly two red shoots and one planting, and moving greens preserves that. The whole-lap argument therefore excludes every unextended mixture of those routes. | The red and planting counts are confirmed. The exclusion is consistent on paper, using the whole-lap red-count argument. |
| Between 5 and 21, the eight odds split into two groups of four. Each group contains one continuing lineage and three new ones. The three new ones supply exactly one red start, one green start and one vine, and this stays true as they advance through later sections together. | Confirmed. The groups are the four children (4x+1), (4x+3), (4x+5), (4x+7) of 1 and of 3. The continuing child is (4x+1). The other three have distinct letters among red start, green start and vine, and the set of those three letters stays complete under repeated planting. Checked for 10,000 odd starts and six further plantings. |
| In the section from 85 up to 341, the level-two list is 113, 213 and 227. Also 227 sits exactly halfway between 113 and 341. | Confirmed and in Lean. |
| At level two, moving three sections ahead adds two members. | Confirmed. The level-two counts are 1, 1, 1, 3, 3, 3, 5, 5, 5, 7, 7, 7, 9. The step from section 1 to section 4 is in Lean. |
| At level three, moving nine sections ahead gives counts 0, 23, 82, 177 and 308. The increases are 23, 59, 95 and 131, and each increase grows by 36. | Confirmed by the stored counting formula. The increases and the second differences are in Lean. |
| The displayed table of section sizes and level counts, from section 1–3 through section 5,461–21,843. | Confirmed by direct counting of branching levels. |
| Below 5, branching level two already occurs, because 3 is reached through 5. | Confirmed and in Lean. |
| Exact counting rule for every fixed branching level. Level 2, spacing 3, first difference 2. Level 3, spacing 9, second difference 36. Level 4, spacing 27, third difference 5,832. Level 5, spacing 81, fourth difference 8,503,056. The rule also accommodates prescribed finite limb profiles. | The displayed invariants match (2^{d-1} Q^{d-2}) with (Q = 3^{d-1}), and those values are in Lean. The stored checker confirms the highest difference through level 5, including profile observations. The general rule for every level is consistent on paper. |
| Every disconnected odd member would force at least three distinct disconnected members three sections higher. Different starting members produce disjoint groups. | Consistent on paper. The stored checker confirms that the three representatives are distinct and disjoint through starting section 7, and that one keeps its level while two add one level, except for the trunk anchor. |
| Of the 512 odds from 341 up to 1,365, only 871 and 1,161 remain unresolved after 64 parent steps. That certifies the section from 5 up to 21. | Confirmed. Both 871 and 1,161 are unresolved after 64 steps, and their levels are 65 and 66. Every odd in the section from 5 up to 21 reaches 1. The certificate argument is consistent on paper. |
| Dimensionality table: 16–31 has maximum 16 and 24, and one below 18, 20, 27, 28 and 30. The next two sections are the doubles of those lists. | Confirmed when dimensionality means the number of prime factors counted with multiplicity. Those values are in Lean. |
| Every fixed distance below maximum dimensionality eventually reproduces itself exclusively through doubling. | Consistent on paper. The displayed sections show the doubling. |
| A sufficient bound for every section remains open, and controlling how the levels collectively fill each section is still open. | Consistent. Nothing in this share supplies that bound. |

## Pages read later

All 10 pages of Sections-and-levels.pdf were read. The earlier checks agree with the printed pages. No difference was found in the section table, the level-two list 113, 213 and 227, the midpoint 227, the level-three samples, the eight groups of section 1, or the certificate that only 871 and 1,161 remain unresolved after 64 steps.

| Page | Verdict |
|---|---|
| 1. Section table and the statement of the counting rule. | Confirmed by direct counting. |
| 2. Top layers of prime-factor counts repeat by doubling once the odd products are large enough. | The displayed lists are confirmed. The eventual scaling for every fixed distance is consistent on paper. |
| 3. Four children, parents \(4x+1\), \(6x+5\), \(3x+4\), \(6x+11\), and the three next-move patterns. | Confirmed. |
| 4. Level two is \(1+2\lfloor k/3\rfloor\), with the displayed pairs and midpoints. | Confirmed through section 12. The step of two every three sections is in the new module. |
| 5. Fixed-level difference \(2^{d-1} Q^{d-2}\), with \(Q=3^{d-1+h}\). Section 9,000,000 has 18,000,005,000,000 members at level three. | The displayed constants and the example are confirmed. The general law for every level is consistent on paper. |
| 6. Three representatives three sections higher, from one sister, one green source and one red source. | Confirmed for every odd start above 1 in sections 1 through 5. The general construction is consistent on paper. |
| 7. Eight groups from section 1 into section 4, and \(U(k+3,L)\ge 3U(k,L)\). Only 871 and 1,161 remain after 64 steps. | Confirmed. The certificate implication is in the new module. |
| 8–9. Counting proof by moving the section with the parent, and the constant difference. | Consistent on paper. The endpoint and valuation steps were not formalized in full. |
| 10. A sufficient target: for every section \(k\), some \(t\) and \(L\) with fewer than \(3^t\) unresolved members in section \(k+3t\). No proof of that bound for every \(k\). | Consistent on paper. The bound remains open. |

Unread pages: none.

The attached 18-page file is the earlier Across-the-plantings note. It was not reviewed here.

## Earlier open items

The sinus-history surplus discrepancy, 5 against 1, is not addressed in the new part.

The sister-lineage open items are not resolved: reconstruction of a legal start from the converse, a lifting that realizes every divisor, and the full repeated-row bound.

The missing checker options `--tail` and `--collar` are still missing.

Unread pages 9, 10 and 15–18 of the planting-horizon note are not revisited by the new part.
