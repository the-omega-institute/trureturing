using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.OddBlocks;

internal sealed class LastTwoDeletionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/OddBlocks/LastTwoDeletion";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/ehrenborghapphedmarkhettle2017boxpolynomials");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Two-label deletion transfers the minimum between distinct residual blocks.",
            "external-open-problem-resolution"),
        H("Deleting the two greatest labels"),
        Blocks(
            Entry("sourceStep", "The two deletion branches",
                "Two singleton blocks disappear together. If the labels belong to one block, delete both labels from that block. If they belong to distinct blocks and their residual union is nonempty, transfer its least element to the other residual block to make both sizes odd. The reverse operation transfers the same element back. Marks preserve the order of the deleted labels, with a repeated mark for the common-block branch.",
                DescribeRole.Definition),
            Entry("remove_attachEnds", "Recovery of the residual split",
                "Start with an ordered split of a subset of the ground set into two even halves and an odd-block partition of its complement. Adjoin two distinct fresh labels, one to each half, then delete them from their marked blocks. This recovers both halves and the complementary partition, including when both halves are empty. The distinct-block deletion equivalence uses this law as its right inverse.",
                DescribeRole.Theorem)
        ), []));

    private static DocumentBlock Entry(string name, string title, string prose, DescribeRole role,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create("odd-blocks-" + name.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Module + "." + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), role,
            openProblemResolutionClaim: resolution);
}
