using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.OddBlocks;

internal sealed class SegmentCutsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/OddBlocks/SegmentCuts";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/ehrenborghapphedmarkhettle2017boxpolynomials");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Moving the first paired cut reverses the sign on pairs of restricted-growth words.",
            "external-open-problem-resolution"),
        H("The first paired cut"),
        Blocks(
            Entry("stepCut", "Adjacent cut pairing",
                "Pair 0 with 1, 2 with 3, and so on at each level. The terminal cut is unmatched exactly when the segment length is even.",
                DescribeRole.Definition),
            Entry("involute_at_first", "The first eligible level determines the move",
                "Concatenate the two ordinary words at each common record and retain their cut. The move pairs the cut at the least eligible level and leaves all other cuts and letters fixed.",
                DescribeRole.Theorem),
            Entry("involute_involutive", "Reapplying the move restores the cuts",
                "Toggling a paired cut preserves the set of eligible levels, so reapplication selects the same first level and restores its cut. If there is no eligible level, the move fixes the pair.",
                DescribeRole.Theorem),
            Entry("fixed_iff", "The terminal cuts are exactly the survivors",
                "A fixed object has even segment lengths and each cut at its right endpoint.",
                DescribeRole.Theorem)
        ), []));

    private static DocumentBlock Entry(string name, string title, string prose, DescribeRole role,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create("odd-blocks-" + name.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Module + "." + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), role,
            openProblemResolutionClaim: resolution);
}
