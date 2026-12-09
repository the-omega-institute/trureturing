using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.HomologicalAlgebra.EilenbergZilber;

internal sealed class SingularShuffleProductDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/HomologicalAlgebra/EilenbergZilber/SingularShuffleProduct";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The mod-two shuffle product of simplicial chains satisfies the boundary, additivity, naturality and vertex identities.",
        H("Mod-two shuffle products of simplicial chains"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("simplicial-chain-mod-two"),
                DeclarationHandle.Create(Owner + ".SimpChain"),
                H("Chains with coefficients in the field of two elements"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A degree-n chain is a homomorphism from the coefficient module into degree n of the simplicial chain complex."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("shuffle-product-mod-two"),
                DeclarationHandle.Create(Owner + ".shuffleProduct"),
                H("Shuffle product along a simplicial map"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Given a simplicial map from the product of two simplicial sets to a third, the shuffle product sends a pair of chains to a chain in the target of degree the sum of their degrees."))),
                DescribeRole.Definition),
            Law("shuffle-product-boundary", "shuffle_product_boundary", "Boundary in positive degrees",
                "When both input degrees are positive, the boundary is the sum of the products obtained by taking the boundary of one input at a time."),
            Law("shuffle-product-boundary-left", "shuffle_product_boundary_left", "Boundary with right degree zero",
                "When the left degree is positive and the right degree is zero, the boundary is the product of the left boundary and the original right chain."),
            Law("shuffle-product-boundary-right", "shuffle_product_boundary_right", "Boundary with left degree zero",
                "When the right degree is positive and the left degree is zero, the boundary is the product of the original left chain and the right boundary."),
            Law("shuffle-product-add-left", "shuffle_product_add_left", "Additivity in the left chain",
                "For a fixed map and right chain, the product of a sum of left chains is the sum of the two products."),
            Law("shuffle-product-add-right", "shuffle_product_add_right", "Additivity in the right chain",
                "For a fixed map and left chain, the product of a sum of right chains is the sum of the two products."),
            Law("shuffle-product-natural", "shuffle_product_natural", "Naturality for commuting endomorphisms",
                "Suppose the product map intertwines the product of two input endomorphisms with a target endomorphism. Applying the induced chain maps before the shuffle product gives the same chain as applying the target chain map afterward."),
            Law("shuffle-product-vertex", "shuffle_product_vertex", "Product of vertex generators",
                "The product of the two degree-zero generators is the generator of the image of the pair of vertices."))));

    private static DocumentBlock Law(string id, string name, string title, string statement) =>
        Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Owner + "." + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement))), DescribeRole.Theorem);
}
