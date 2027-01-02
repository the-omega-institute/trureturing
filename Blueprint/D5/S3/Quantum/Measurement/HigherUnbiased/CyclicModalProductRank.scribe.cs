using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.HigherUnbiased;

internal sealed class CyclicModalProductRankDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Measurement/HigherUnbiased/CyclicModalProductRank.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CyclicModalProductRank", H("Cyclic Modal Product Rank"), Blocks(
            Paragraph(Text("Exact isometry of closed disjoint modal product spaces derived from protected contrast bases, and cyclic dimension inequalities forcing binary group sizes.")),
            Describe.Lean(DescribeId.Create("tensor-pair-inner"), DeclarationHandle.Create(Prefix + "tensor_pair_inner"),
                H("tensor pair inner"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Inner product of actual expanded centered mixed products."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("closed-cross-product-inner"), DeclarationHandle.Create(Prefix + "closed_cross_product_inner"),
                H("closed cross product inner"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Product inner Gram for two disjoint closed contrast groups."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("closed-product-matrix"), DeclarationHandle.Create(Prefix + "closedProductMatrix"),
                H("closedProductMatrix"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The literal tensor coefficient matrix of cross-products supported in a third group."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("closed-product-matrix-gram"), DeclarationHandle.Create(Prefix + "closedProductMatrix_gram"),
                H("closedProductMatrix gram"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Cross-product coefficient matrix is a scaled isometric injection, not just pointwise nonzero."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("closed-product-dim-bound"), DeclarationHandle.Create(Prefix + "closed_product_dim_bound"),
                H("closed product dim bound"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("closed product dim bound."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cyclic-dimensions-one"), DeclarationHandle.Create(Prefix + "cyclic_dimensions_one"),
                H("cyclic dimensions one"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Three positive group dimensions linked by all three product injections must be binary."))), DescribeRole.Theorem)
        )));
}
