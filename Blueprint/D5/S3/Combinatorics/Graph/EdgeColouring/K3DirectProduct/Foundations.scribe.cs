using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.EdgeColouring.K3DirectProduct;

internal sealed class K3DirectProductFoundationsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/EdgeColouring/K3DirectProduct/Foundations.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The three-row direct product has constant degree and an offset decomposition.",
        H("The three-row complete graph direct product"),
        Blocks(
            Describe.Lean(DescribeId.Create("direct-product"), DeclarationHandle.Create(Owner + "directProduct"),
                H("Product adjacency"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("On Fin 3 × ZMod n, two vertices are adjacent exactly when both coordinates differ."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("direct-product-degree"), DeclarationHandle.Create(Owner + "directProduct_degree"),
                H("Degree"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For positive n, there are two other rows and n−1 other columns. Each vertex therefore has degree 2(n−1)."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("edge-offset"), DeclarationHandle.Create(Owner + "edgeOffset"),
                H("Column offset"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For distinct rows, the offset is the higher row's column minus the lower row's column. It is zero on equal rows. Swapping the two endpoints preserves the offset."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("factor-graph"), DeclarationHandle.Create(Owner + "factorGraph"),
                H("Offset factor"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each factor retains exactly the product edges of its specified offset."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("direct-product-edge-factorization"),
                DeclarationHandle.Create(Owner + "directProduct_edge_factorization"),
                H("Exact offset factorization"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every edge belongs to exactly one nonzero offset factor. Its endpoints differ in column, so their oriented column difference is nonzero."))),
                DescribeRole.Theorem))));
}
