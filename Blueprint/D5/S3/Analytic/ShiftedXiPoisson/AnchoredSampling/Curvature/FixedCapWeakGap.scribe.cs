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
                        "Fix 0 < c < 1 and unit anchor weight. The inner and outer weights "
                        + "are ε s(ε) and ε (1 − s(ε)) for any share that lies in [0,1] "
                        + "for sufficiently small ε > 0. Let Q(ε) be the infimum of the "
                        + "normalized cost Hessian over 0 < u < v ≤ 1 and Euclidean unit "
                        + "directions. The normalized cost is c³ F(cu, cv).")),
                    Paragraph(Text(
                        "Let ρ be the root of P(x) = 40 − 76x + 53x² − 24x³ in "
                        + "(0.82224, 0.82225). Set m = min(1, ρ/c) and x = cm. The "
                        + "pure-anchor infimum is q = (8 − 7x + 6x²)/(2(1 − x)m⁵). "
                        + "Both gaps give b = (x² − 2x + 4)/(4m²(2 − x)(1 − x)). "
                        + "Write A = (30x² − 33x + 36)/((1 − x)m⁷).")),
                    Paragraph(Text(
                        "Below ρ take n = 1 and a = P(c)/(2(1 − c)²). Above ρ take "
                        + "n = 2 and a = A. At c = ρ take n = 2 and add "
                        + "c(76 − 106c + 72c²)/(4(1 − c)²) to A. This radial term comes "
                        + "from the constraint that the mean plus the half-gap is at most one.")),
                    Paragraph(Text(
                        "With k = (3b/(na))^(1/(n+3)), the quotient (Q(ε) − q)/ε^(n/(n+3)) "
                        + "tends to (1 + n/3) a k^n as ε decreases to zero. "
                        + "This is the minimum of a y^n + b/y³ over y > 0.")),
                    Paragraph(Text(
                        "The anchor floor confines near minimizers away from zero depth. "
                        + "The equality case at repeated depth forces the anti-diagonal "
                        + "direction. At the root, the mixed Hessian entry loses its "
                        + "linear term, so the estimate after optimizing direction retains "
                        + "the quadratic half-gap coefficient. A trial with half-gap "
                        + "k ε^(1/(n+3)) approaches the scalar minimum. Keep the trial's "
                        + "mean fixed at an interior minimizer and lower it by the half-gap "
                        + "at the endpoint."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "FixedCapAnchorRadial")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "WeightedJointCurvatureLimit")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "WeightedCappedLimit")),
        ]));
}
