using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature;

internal sealed class PureAnchorCurvatureLimitDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/PureAnchorCurvatureLimit";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Evaluate the limiting curvature when only the anchor weight is positive",
        H("The exact curvature coefficient for the anchor weight alone"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("pure-anchor-curvature-limit"),
                DeclarationHandle.Create(Module + ".pure_anchor_curvature_limit"),
                H("The extended depth corner attains the limiting curvature"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Set the inner and outer weights to zero and fix the anchor weight α > 0. "
                        + "For 0 < c ≤ 1, let m(c) be the supremum of the real m for which the "
                        + "transformed cost F(a,b) minus m(a² + b²)/2 is convex on 0 < a < b ≤ c. "
                        + "Then c⁵m(c) tends to 4α as c decreases to zero.")),
                    Paragraph(Text(
                        "The limiting cost is G(u,v) = α(u⁻²v⁻¹ + u⁻¹v⁻²). On 0 < u ≤ v ≤ 1, "
                        + "its second derivative in every Euclidean unit direction is at least 4α. "
                        + "A unit direction parallel to (1, −1) attains equality at (1, 1). "
                        + "Every other depth pair gives strictly greater curvature in every unit "
                        + "direction. The corner is approached by strictly ordered depths.")),
                    Paragraph(Text(
                        "At finite normalized scales 0 ≤ c ≤ 1/2, the anchor cost extends smoothly "
                        + "across the equal-depth boundary. The logarithmic curvature of the first "
                        + "summand and convexity of the second give a unit-direction floor of "
                        + "3α/(4u²v). This separates the minima from u = 0 on a common compact set. "
                        + "Joint continuity gives convergence of the minima, and density of the "
                        + "strictly ordered depths connects them to the rescaled physical modulus.")),
                    Paragraph(Text(
                        "The limiting Rayleigh form scales by v⁻⁵. On the edge v = 1, its "
                        + "derivative with respect to x = 1/u is strictly positive on unit "
                        + "directions by a sum of squares. At x = 1, the matrix after division by α "
                        + "has diagonal 8 and off-diagonal 4, so its smaller eigenvalue is 4."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedTransition")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/PureOuterCurvatureLimit")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeightedCappedLimit")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedOuterResidual")),
        ]));
}
