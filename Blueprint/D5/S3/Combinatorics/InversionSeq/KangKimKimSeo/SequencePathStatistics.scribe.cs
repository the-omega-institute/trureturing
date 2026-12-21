using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.InversionSeq.KangKimKimSeo;

internal sealed class KangKimKimSeoSequencePathStatisticsDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/kang2026avoiding");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Removing the maximum preserves validity and exposes the recursion and the length, distinct count and rank bounds.",
        H("Bounds of the sequence fibres"),
        Blocks(
            Node("sequenceBounds", "Bounds of the sequence fibres",
                "The source imposes the one-based inversion bound, excludes a subsequence a, b, c with b < a < c, and allows each value to occur at most twice. Rank is the first descent position minus the maximum minus one, with a final sentinel. Every fibre satisfies m ≤ n ≤ 2m and every specified rank satisfies t ≤ n − m.", DescribeRole.Theorem)),
        []));

    private static DocumentBlock Node(string declaration, string title, string prose, DescribeRole role) =>
        Describe.Lean(
            DescribeId.Create("kang-kim-kim-seo-" + declaration.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create("D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/SequencePathStatistics." + declaration),
            H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), role);
}
