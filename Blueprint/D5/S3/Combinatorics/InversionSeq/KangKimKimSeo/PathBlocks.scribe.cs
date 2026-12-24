using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.InversionSeq.KangKimKimSeo;

internal sealed class KangKimKimSeoPathBlocksDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/kang2026avoiding");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Block cursors turn strictly positive words into legal simple H-paths and recover them.",
        H("Paths and block words"),
        Blocks(
            Node("pathWordEquiv", "Paths and block words",
                "A block records a vertical choice and two loss coordinates. The path decoder tracks the initial and final blocks as well as every intermediate step. Both round trips preserve the UD count, vertical count and prescribed final height.", DescribeRole.Definition),
            Node("prependEquiv", "Initial step of a source path",
                "Prepending the initial (1, 1) converts the H-path to a nonempty source D-path.", DescribeRole.Definition)),
        []));

    private static DocumentBlock Node(string declaration, string title, string prose, DescribeRole role) =>
        Describe.Lean(
            DescribeId.Create("kang-kim-kim-seo-" + declaration.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create("D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/PathBlocks." + declaration),
            H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), role);
}
