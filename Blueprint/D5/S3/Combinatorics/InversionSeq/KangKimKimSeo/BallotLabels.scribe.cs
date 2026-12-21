using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.InversionSeq.KangKimKimSeo;

internal sealed class KangKimKimSeoBallotLabelsDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/kang2026avoiding");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Reflection pairs negative labels with excluded positive labels, and finite cancellation removes a common summand.",
        H("Ballot reflection"),
        Blocks(
            Node("negativeBallotEquiv", "Ballot reflection",
                "For (r + 1)L ≤ U + 1, the forward map exchanges a step with a star. The inverse removes the star at the first global minimum and recovers the colour from the drop in the running minimum. This identifies negative labels with excluded zero-mark positive labels.", DescribeRole.Definition),
            Node("sumRemoveFin", "Cancellation of a finite common summand",
                "Deleting each common label in a finite enumeration bypasses that label in both directions. Each deletion preserves both inverse laws.", DescribeRole.Definition)),
        []));

    private static DocumentBlock Node(string declaration, string title, string prose, DescribeRole role) =>
        Describe.Lean(
            DescribeId.Create("kang-kim-kim-seo-" + declaration.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create("D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/BallotLabels." + declaration),
            H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), role);
}
