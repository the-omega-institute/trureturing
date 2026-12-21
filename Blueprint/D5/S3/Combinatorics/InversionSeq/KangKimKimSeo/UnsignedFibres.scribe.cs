using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.InversionSeq.KangKimKimSeo;

internal sealed class KangKimKimSeoUnsignedFibresDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/kang2026avoiding");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The unsigned equivalence works at fixed south-step count. The labels carry position tags from the word obtained by undoing the marked rotation.",
        H("Surviving labels"),
        Blocks(
            Node("restrictedLabelsEquiv", "Surviving labels",
                "After pairing the negative labels and cancelling the common family, the surviving labels have a nonzero mark or satisfy the ballot restriction. The tags record the vertical positions and the subset of south positions in that unrotated word.", DescribeRole.Definition),
            Node("survivingLabels_card", "Cardinality of surviving labels",
                "For positive mark count and the ballot size bound, the cardinality is the positive-label count minus the negative-label count. When L = 0 the negative family is empty.", DescribeRole.Theorem)),
        []));

    private static DocumentBlock Node(string declaration, string title, string prose, DescribeRole role) =>
        Describe.Lean(
            DescribeId.Create("kang-kim-kim-seo-" + declaration.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create("D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/UnsignedFibres." + declaration),
            H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), role);
}
