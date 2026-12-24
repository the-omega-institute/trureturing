using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class ForcedCoreProductDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ForcedCoreProduct.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The intersection of members through a point controls the replication of a forced pair.",
        H("Forced pairs in a cooling shadow"),
        Blocks(
            Describe.Lean(DescribeId.Create("common-core"),
                DeclarationHandle.Create(Prefix + "commonCore"),
                H("Common points of a finite family"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The common core consists of the vertices in every member of the family."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("maximum-clique-core-union"),
                DeclarationHandle.Create(Prefix + "maximum_clique_core_union"),
                H("Intersection and union of maximum cliques"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "This finite form of Hajnal's clique lemma follows the argument in Research 23. "
                    + "For any nonempty family of maximum cliques of size r, the intersection and union "
                    + "sizes sum to at least twice r. When adding a clique, its overlap with the old union "
                    + "together with the old core is still a clique. Thus any loss from the core is "
                    + "at most the gain in the union."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("forced-core-product"),
                DeclarationHandle.Create(Prefix + "forced_core_product_112"),
                H("Product bound for a forced pair"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "On 112 points, assume every nine-set meets every ordinary eleven-block in at most "
                    + "one point and the shadow has no ten-clique. If every member through an active x "
                    + "contains a distinct y, their union misses both ordinary neighborhoods. For "
                    + "replications 10 - a and 10 - b its size is at most 12 + ab. The clique lemma "
                    + "therefore gives a core of size c satisfying c + ab at least six."))), DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PackingCommonMisses"))]));
}
