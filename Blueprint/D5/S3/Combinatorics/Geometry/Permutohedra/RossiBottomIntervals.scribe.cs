using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Geometry.Permutohedra;

internal sealed class RossiBottomIntervalsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Geometry/Permutohedra/RossiBottomIntervals";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/rossi2026permutohedron");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The blockwise increasing permutation minimizes the first label from bottom.",
        H("The first cover in an interval from bottom"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("rossi-inversions-position-count"),
                DeclarationHandle.Create(Module + ".inversionCount_eq_card_positions"),
                H("Inversions in position order"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For any permutation p of Fin n, its inversion count equals the number of pairs of positions i and j with i strictly below j and p(j) strictly below p(i). Applying p in both coordinates gives the bijection to the value-indexed pairs that define the count."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("rossi-sorted-atom-minimum"),
                DeclarationHandle.Create(Module + ".sortedAtom_unique_minimum"),
                H("Unique minimum inversion atom"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For any ordered partition of Fin n, list the blocks in order and their entries in increasing order. The atom of this permutation covers bottom and lies below the partition. Every other permutation whose atom lies below the partition has a strictly larger inversion count.")),
                    Paragraph(Text("An atom below the target lists each target block contiguously and in target order. Inversions between blocks are therefore constant. The sorted atom has no within-block inversions, and any different atom below the target has an adjacent descent inside a target block."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("rossi-sorted-first-merge"),
                DeclarationHandle.Create(Module + ".sortedAtomBelow_first_cover_increases"),
                H("First merges from the sorted atom"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For n at least one, a first merge from the blockwise increasing atom that stays below the target deletes a uniquely determined free cut rank and has both merge-label values strictly greater than the bottom label. Each available cut is good, and that cut together with the good cuts to its right gives distinct noninverted adjacent pairs. From any other atom below the target, an available descent gives a bad merge whose label is strictly below the bottom label. These calculations use rank zero at the atom."))),
                DescribeRole.Theorem))));
}
