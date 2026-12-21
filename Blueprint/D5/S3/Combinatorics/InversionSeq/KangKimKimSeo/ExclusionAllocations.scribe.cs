using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.InversionSeq.KangKimKimSeo;

internal sealed class KangKimKimSeoExclusionAllocationsDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/kang2026avoiding");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Decrementing selected positive final coordinates reduces the loss budget. A weak allocation records the losses of a word.",
        H("Word allocations"),
        Blocks(
            Node("wordAllocationEquiv", "Word allocations",
                "The equivalence extracts the vertical positions, the south positions among them, and a weak allocation of the losses. The inclusion-exclusion construction separately decrements each selected positive coordinate of the final block.", DescribeRole.Definition)),
        []));

    private static DocumentBlock Node(string declaration, string title, string prose, DescribeRole role) =>
        Describe.Lean(
            DescribeId.Create("kang-kim-kim-seo-" + declaration.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create("D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/ExclusionAllocations." + declaration),
            H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), role);
}
