using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.AngularReadouts;

internal sealed class FixedQueryCosinePairsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A fixed finite integer cube identifies an unordered pair of real projective cosine gates.",
        H("Fixed integer queries for two projective cosine gates"),
        Blocks(
            Describe.Lean(DescribeId.Create("fixed-cube-cosine-pairs"),
                DeclarationHandle.Create("D5/S3/Geometry/AngularReadouts/FixedQueryCosinePairs.cube_recovers"),
                H("Recovery of a pair on the integer cube"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("In four real dimensions, use every nonzero integer query whose coordinate magnitudes are at most the integer radius. For every radius at least 31 this finite set determines an unordered pair of projective directions from the sum of their gate values at threshold one eighth. The same fixed set works for all real directions, including a pair with repetition.")),
                    Paragraph(Text("Choose unit representatives with nonnegative mutual inner product. Rounding 28 times the unit vector in their sum direction and allowing three positions on either side in each coordinate gives a product grid of seven integers per coordinate. It lies in the cube of radius 31. Both gates are strictly active throughout that grid.")),
                    Paragraph(Text("Multiplication by the squared query norm gives two unclipped quadratics on this grid. Any competing pair realizes one of three nonempty activity patterns at each point. The product of their three quadratic differences vanishes on the grid, so multivariate interpolation forces one difference to be identically zero. The coordinate trace counts the active terms, since each individual quadratic has trace one half. Thus the sum of the two rank-one quadratic forms agrees everywhere.")),
                    Paragraph(Text("The summed forms determine a nonorthogonal unordered pair, including the repeated case. For an orthogonal pair a second grid centered on one representative isolates its single quadratic, and subtraction identifies the other direction. The prior three-direction obstruction applies to every fixed finite integer query set. The radius 31 is sufficient."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Geometry/AngularReadouts/ProjectiveCosineGates")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Geometry/AngularReadouts/FixedQueryCosineCollision"))
        ]));
}
