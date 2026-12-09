using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.Antipodal;

internal sealed class HopfStiefelLowDimensionsDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/HomologicalAlgebra/hopf1940realalgebra");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Bilinear product zeros in two dimension triples used in the five-by-five spectrum bound.",
        H("Two Hopf–Stiefel obstructions"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("product-zero-in-three-by-five-to-six"),
                DeclarationHandle.Create(
                    "D5/S3/Topology/Antipodal/HopfStiefelLowDimensions.product_zero_obstruction_3_5_6"),
                H("Three and five input dimensions, six output dimensions"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "For every real bilinear map from ℝ³ × ℝ⁵ to ℝ⁶, there are nonzero vectors " +
                        "in the two inputs whose image under the map is zero.")),
                    Paragraph(Text(
                        "If no such pair exists, normalizing the nonzero outputs gives a map " +
                        "from S² × S⁴ to S⁵ that is odd in each input. The singular shuffle " +
                        "combines the two antipodal chain sequences over the field with two " +
                        "elements. The odd coefficient 15 gives a chain sequence of length six " +
                        "with a single point in degree zero. The sphere S⁵ excludes this sequence."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("product-zero-in-four-by-five-to-seven"),
                DeclarationHandle.Create(
                    "D5/S3/Topology/Antipodal/HopfStiefelLowDimensions.product_zero_obstruction_4_5_7"),
                H("Four and five input dimensions, seven output dimensions"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "For every real bilinear map from ℝ⁴ × ℝ⁵ to ℝ⁷, there are nonzero vectors " +
                        "in the two inputs whose image under the map is zero.")),
                    Paragraph(Text(
                        "If no such pair exists, the normalized map from S³ × S⁴ to S⁶ is odd " +
                        "in each input. In the shuffle of the two antipodal chain sequences, " +
                        "the coefficient 35 is odd. It gives a chain sequence of length seven " +
                        "with a single point in degree zero. The sphere S⁶ excludes this sequence."))),
                DescribeRole.Theorem))));
}
