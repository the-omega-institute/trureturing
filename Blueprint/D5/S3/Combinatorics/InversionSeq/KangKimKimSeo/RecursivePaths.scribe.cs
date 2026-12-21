using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.InversionSeq.KangKimKimSeo;

internal sealed class KangKimKimSeoRecursivePathsDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/kang2026avoiding");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The three insertion rules give inverse maps between avoiding sequences and source paths.",
        H("Recursive H-path correspondence"),
        Blocks(
            Node("sequencePathEquiv", "Recursive H-path correspondence",
                "Removing the maximum recovers the preceding sequence and the terminal step or step pair. The inverse implements all three insertion rules. For a nonempty sequence the resulting H-path has n − 1 steps, m − 1 UD steps, and height t when rank t is specified.", DescribeRole.Definition),
            Node("sequenceDPathEquiv", "Recursive D-path correspondence",
                "For nonempty sequences the H-path is preceded by the initial (1, 1) step. The empty H-path decodes to the sequence [0]. The separate D-path maps send the empty sequence to the empty path and back.", DescribeRole.Definition)),
        []));

    private static DocumentBlock Node(string declaration, string title, string prose, DescribeRole role) =>
        Describe.Lean(
            DescribeId.Create("kang-kim-kim-seo-" + declaration.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create("D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/RecursivePaths." + declaration),
            H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), role);
}
