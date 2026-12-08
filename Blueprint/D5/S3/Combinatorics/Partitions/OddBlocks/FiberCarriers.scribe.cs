using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.OddBlocks;

internal sealed class FiberCarriersDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/OddBlocks/FiberCarriers";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/ehrenborghapphedmarkhettle2017boxpolynomials");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Ordered minima, even tails, and marked blocks on finite ground sets.",
            "external-open-problem-resolution"),
        H("Ordered minima and even tails"),
        Blocks(
            Entry("Source", "All odd-block partitions",
                "All partitions of the zero-based ground set of size m + 2r into exactly 2r nonempty blocks. Each block has odd size.",
                DescribeRole.Definition),
            Entry("LiteralTarget", "The printed target",
                "Order the r blocks by minimum. Compare the parity of each minimum with its block index. Switching both values to one-based numbering preserves this test.",
                DescribeRole.Definition),
            Entry("Target", "The corrected target",
                "The number of positions strictly after the final minimum is even. The empty partition satisfies the tail condition.",
                DescribeRole.Definition),
            Entry("tail_iff_even_excess", "The tail and the excess have the same parity",
                "At positive block count the final minimum has the parity of the final block index. For a ground set of size n with final minimum at zero-based position p, the number of labels strictly after p is n − 1 − p and has the same parity as the excess m.",
                DescribeRole.Theorem)
        ), []));

    private static DocumentBlock Entry(string name, string title, string prose, DescribeRole role,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create("odd-blocks-" + name.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Module + "." + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), role,
            openProblemResolutionClaim: resolution);
}
