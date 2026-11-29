using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.KPlancherel;

internal sealed class RectangleProductDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/KPlancherel/RectangleProduct";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/AlgebraicCombinatorics/linussonozdemir2025kplancherel"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Split the rows above and below the inserted rectangle. The cross-root Laurent product separates the block's Jacobi–Trudi factor and preserves the external root shifts. The squarefree coefficient comparison gives the multiplicative scalar identity.", H("RectangleProduct"), Blocks(
            Paragraph(Text("Split the rows above and below the inserted rectangle. The cross-root Laurent product separates the block's Jacobi–Trudi factor and preserves the external root shifts. The squarefree coefficient comparison gives the multiplicative scalar identity.")),
            Describe.Lean(DescribeId.Create("rectangleproduct-sourcepolynomial-add-rectangle"),
                DeclarationHandle.Create(Module + ".sourcePolynomial_add_rectangle"), H("sourcePolynomial_add_rectangle"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rectangleproduct-sourcepolynomial-hasvalue"),
                DeclarationHandle.Create(Module + ".sourcePolynomial_hasValue"), H("sourcePolynomial_hasValue"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rectangleproduct-rectangleproduct-of-polynomial"),
                DeclarationHandle.Create(Module + ".rectangleProduct_of_polynomial"), H("rectangleProduct_of_polynomial"),
                StatementSource.WithoutFormula(), Provenance, Blocks(), DescribeRole.Theorem)), []));
}
