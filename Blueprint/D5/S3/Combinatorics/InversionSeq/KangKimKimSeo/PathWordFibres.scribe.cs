using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.InversionSeq.KangKimKimSeo;

internal sealed class KangKimKimSeoPathWordFibresDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/kang2026avoiding");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The path to word map preserves the number of south steps and the ranked or unranked endpoint condition.",
        H("The south-step decomposition"),
        Blocks(
            Node("indexedFibresEquiv", "The south-step decomposition",
                "The indexed words are partitioned by the actual number j of south steps. The final block restriction uses one reserved coordinate in the unranked case and two in the ranked case. The total increment is one without specified rank and t + 1 at rank t.", DescribeRole.Definition)),
        []));

    private static DocumentBlock Node(string declaration, string title, string prose, DescribeRole role) =>
        Describe.Lean(
            DescribeId.Create("kang-kim-kim-seo-" + declaration.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create("D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/PathWordFibres." + declaration),
            H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), role);
}
