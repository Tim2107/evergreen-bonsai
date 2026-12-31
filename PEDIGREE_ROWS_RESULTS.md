# Pedigree rows — check of share 6b365404

Source: messages after share 6b36500f, extracted to the clean transcript share_6b365404_clean.md (indices 2698–2706). There are no code cells and no attachments, so share_6b365404_src/ is empty. Nothing was unreadable.

The new part is a naming proposal. The preceding sequence of shoots and plantings that produced a seed is called its pedigree, and how far back it is read is the pedigree depth. The limb profile is what grows from the seed toward its vine.

## Claims

| # | Claim | Verdict |
|---|---|---|
| 1 | Rows 0 to 5 of the R2 G1 R1 table have seeds 557, 2,501, 4,445, 6,389, 8,333, 10,277 and bearers 139, 625, 1,111, 1,597, 2,083, 2,569. | Confirmed. In Lean. |
| 2 | The bearers arose by short shoot, long shoot, short shoot, planting, short shoot, long shoot. | Confirmed, taking "how the bearer arose" as the move from the odd node before the bearer. Each bearer has exactly one odd node before it. The nodes before are 209, 469, 1,667, 399, 3,125, 1,927. In Lean. |
| 3 | The pattern repeats as short, long, short, planting. | Confirmed for every row. The origin of an odd bearer is read from its residue modulo eight, and the bearer of row j is 139 + 486 j. In Lean for every row. |
| 4 | Every seed in the table has the same limb profile, while the pedigrees differ. | Confirmed. All six displayed seeds follow R2 G1 R1 and end at a vine. In Lean. |
| 5 | The bearer spacing is twice an odd power of three. | Confirmed: 486 = 2 · 3^5. In Lean. |
| 6 | Every finite pedigree occurs within every full limb table. | Confirmed numerically for pedigrees of depth 1 to 5 in seven tables (R2 G1 R1, R, G, R G2, R3, G R2 G, G2 R G), over the first 16,384 rows. No pedigree was missing. The general argument is sound: the bearer step is twice an odd number, so the bearers run through every odd residue modulo any power of two, and a pedigree with d doublings is fixed by the bearer modulo 2^d. Not formalized in general. |
| 7 | A pedigree with d doublings before the final planting occurs exactly once every 2^d rows. | Confirmed numerically in the same range. In Lean for the R2 G1 R1 table, depths 1 to 3, over rows 0 to 63. "Before the final planting" means the doublings of the backward moves into the bearer; the planting from bearer to seed is not counted. |
| 8 | The pedigree supplies type-2 information and the prescribed future supplies type-3 information, and a closed route needs the two to agree around the whole path. | Consistent with the earlier readings: the pedigree is fixed by binary residues and the limb profile by ternary ones. This is an interpretation, not a new proved statement. |

## Lean

PedigreeRows.lean imports ThroughPlanting and has 11 theorems. It is pure Nat, builds with warnings as errors, uses no sorry and no native_decide, and every theorem depends only on the standard axioms or on none.

VerifyStructural could not import the new module: it already fails when a later module is imported, because ShrinkingSealed and NoRepeatingLimb declare the same name. The axioms were checked directly instead. VerifyStructural itself still builds.

## Questions

The reply asks whether "pedigree" should be added to the glossary. That is a naming decision for Tim.
