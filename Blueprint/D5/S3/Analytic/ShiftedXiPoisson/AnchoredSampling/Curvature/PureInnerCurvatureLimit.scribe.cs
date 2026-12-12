using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature;

internal sealed class PureInnerCurvatureLimitDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/PureInnerCurvatureLimit";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Evaluate the limiting curvature when only the inner weight is positive",
        H("The exact curvature coefficient for the inner weight alone"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("pure-inner-curvature-limit"),
                DeclarationHandle.Create(Module + ".pure_inner_curvature_limit"),
                H("A unique positive-depth minimizer determined by a polynomial root"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Set the anchor and outer weights to zero and fix the inner weight β > 0. "
                        + "There is a unique real r > 2 at which "
                        + "−12r⁶ + 88r⁵ − 172r⁴ + 192r³ − 255r² + 234r − 72 vanishes. "
                        + "Put L = β · 8(1 + r)⁵(2r − 3) divided by r²(3r − 4)(2r² + 3).")),
                    Paragraph(Text(
                        "For 0 < c ≤ 1, let m(c) be the supremum of the real m for which the "
                        + "transformed cost F(a,b) minus m(a² + b²)/2 is convex on 0 < a < b ≤ c. "
                        + "The quantity c⁵m(c) tends to L as c decreases to zero. The directional "
                        + "second derivative of G(u,v) = β divided by u²(v − u), over 0 < u < v ≤ 1 "
                        + "and Euclidean unit directions, attains its minimum L. Every minimizing "
                        + "depth pair equals (r/(1 + r), 1).")),
                    Paragraph(Text(
                        "The capped curvature limit locates all minima at v = 1. Set r = u/(1 − u) "
                        + "there. After dividing by β, the Hessian is 2(1 + r)⁵/r⁴ times the symmetric "
                        + "matrix with diagonal r² − 2r + 3 and r² and off-diagonal r − r². "
                        + "The scaled determinant divided by the trace gives a lower bound of 30 for "
                        + "0 < r ≤ 2. The ratio 5 and the direction proportional to (1, 21/25) give "
                        + "a curvature below 30.")),
                    Paragraph(Text(
                        "On r > 2 the two eigenvalues are distinct. Differentiating the scaled smaller "
                        + "eigenvalue and eliminating it with the characteristic equation gives the "
                        + "displayed polynomial. Substituting r = 2 + x and dividing by x³ yields an "
                        + "equality between a strictly decreasing function and a strictly increasing "
                        + "function on x > 0. The smaller eigenvalue at this root gives L."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeightedCappedLimit")),
        ]));
}
