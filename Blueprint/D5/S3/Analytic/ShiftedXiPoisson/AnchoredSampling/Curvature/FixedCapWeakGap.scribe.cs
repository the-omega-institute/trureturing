using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature;

internal sealed class FixedCapWeakGapDocument : IScribeDocumentDefinition
{
    private const string Curvature =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Determine the leading curvature correction from small gap weights at a fixed cap",
        H("Sharp weak-gap asymptotics at a fixed cap"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("fixed-cap-weak-gap-asymptotic"),
                DeclarationHandle.Create(Curvature + "FixedCapWeakGap.fixed_cap_weak_gap_asymptotic"),
                H("The weak-gap curvature correction in the three cap regimes"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix a cap 0 < c < 1 and unit anchor weight. Write the inner and outer "
                        + "weights as ε times complementary shares in [0,1]. Over separated "
                        + "depths and Euclidean unit directions, subtract the pure-anchor "
                        + "infimum from the weighted infimum. Divide the difference by "
                        + "ε^(n/(n+3)), with n = 1 for c < ρ and n = 2 for c ≥ ρ. "
                        + "The quotient tends to the minimum of a x^n + b/x³ over x > 0.")),
                    Paragraph(Text(
                        "The pure-anchor theorem gives m = min(1,ρ/c). Both gaps contribute "
                        + "the same positive inverse-cube coefficient b at this depth. "
                        + "For c < ρ, a is the inward radial slope at the cap. For c > ρ, "
                        + "a is the quadratic half-gap coefficient. At c = ρ, add the "
                        + "quadratic radial coefficient because the mean plus half the "
                        + "gap is at most one.")),
                    Paragraph(Text(
                        "The anchor floor confines near minimizers away from zero depth. "
                        + "The equality case at repeated depth forces the anti-diagonal "
                        + "direction. At the root, the mixed Hessian entry loses its "
                        + "linear term, so the estimate after optimizing direction retains "
                        + "the quadratic half-gap coefficient. A trial with half-gap "
                        + "x ε^(1/(n+3)) approaches the scalar minimum. Keep the trial's "
                        + "mean fixed at an interior minimizer and lower it by the half-gap "
                        + "at the endpoint."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "FixedCapAnchorRadial")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "WeightedJointCurvatureLimit")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "WeightedCappedLimit")),
        ]));
}
