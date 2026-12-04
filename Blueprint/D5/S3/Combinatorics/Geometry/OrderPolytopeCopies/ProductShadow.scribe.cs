using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Geometry.OrderPolytopeCopies;

internal sealed class ProductShadowDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/ProductShadow";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Descent/mou2026homotheticbarcodes");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Weighted layers for products of triangles.",
        H("Weighted layers for products of triangles"),
        Blocks(
            Describe.Lean(DescribeId.Create("weighted-layers-le-product-shadow"),
                DeclarationHandle.Create(Module + ".weighted_layers_le_product_shadow"),
                H("A lower bound from output fiber sizes"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Assume the planar summand gives at least the stated planar shadow sizes for sets of at most seven points. For any finite set of pairs with a planar first component and an additive second component, the product shadow is at least the sum of the second-component layer shadow sizes weighted by consecutive increments of the planar bounds. Each contributing layer certifies enough points in the corresponding output fiber, and the certified weights sum to at most that fiber's size."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("product-shadow-bound"),
                DeclarationHandle.Create(Module + ".product_shadow_bound"),
                H("The three-factor shadow bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Assume that adding the planar summand to each planar set of at most seven points gives at least the stated planar shadow bound for that set's size. Then the shadow of the product of three copies of the summand has size at least the threshold value for every real set of at most seven translations. The layer cardinalities form nonincreasing integer partitions. Applying the weighted inequality twice and checking the partitions gives the lower bounds 0, 27, 45, 54, 72, 81, 90 and 99."))),
                DescribeRole.Theorem))));
}
