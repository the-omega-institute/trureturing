using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature;

internal sealed class SubcriticalJointWeakGapDocument : IScribeDocumentDefinition
{
    private const string Curvature =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Determine the curvature correction below the radial threshold",
        H("Joint weak-gap asymptotics below the radial threshold"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("subcritical-joint-weak-gap-asymptotic"),
                DeclarationHandle.Create(
                    Curvature + "SubcriticalJointWeakGap.subcritical_joint_weak_gap_asymptotic"),
                H("Curvature for a cap approaching the threshold from below"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let ρ be the unique root of 40 − 76ρ + 53ρ² − 24ρ³ = 0. "
                        + "As ε decreases to zero, suppose c(ε) tends to ρ and c(ε) < ρ "
                        + "eventually. Set δ = ρ/c(ε) − 1 and suppose ε/δ⁵ tends to zero. "
                        + "Use unit anchor weight and total gap weight ε with any share "
                        + "eventually in [0,1]. Let Q be the infimum of the normalized "
                        + "directional Hessian over 0 < u < v ≤ 1 and Euclidean unit directions.")),
                    Paragraph(Text(
                        "Subtract the pure-anchor infimum q_c(1) at the same cap and divide "
                        + "by δ^(3/4) ε^(1/4). The limit is (4/3) A k, where "
                        + "A = ρ(76 − 106ρ + 72ρ²)/(2(1 − ρ)²), "
                        + "b = (ρ² − 2ρ + 4)/(4(2 − ρ)(1 − ρ)), "
                        + "and k = (3b/A)^(1/4). This is the minimum of Ay + b/y³ for y > 0.")),
                    Paragraph(Text(
                        "At a localized mean m < 1, the radial secant "
                        + "(q_c(m) − q_c(1))/(1 − m) equals −q'_c(x) for m < x < 1. "
                        + "Factoring the radial numerator gives B(ρ,c,x)(δ + 1 − x), "
                        + "where B tends to A. This yields the uniform lower estimate. For a trial "
                        + "with half-gap k(ε/δ)^(1/4) and mean one minus that half-gap, "
                        + "(1 − x)/δ tends to zero and the estimate is sharp.")),
                    Paragraph(Text(
                        "The joint regularization of the gap Hessians supplies b even when "
                        + "the share varies without a limit. The quadratic anchor contribution "
                        + "vanishes on the rescaled trial, which uses the anti-diagonal unit direction.")),
                    Paragraph(Text(
                        "The root equation identifies the zero of the radial derivative, "
                        + "and cap convergence gives the limiting radial and gap coefficients. "
                        + "The strict subcritical inequality gives δ > 0 and puts the anchor "
                        + "minimum at mean one. A fixed cap below ρ retains cap-dependent "
                        + "coefficients. At δ = ε^(1/5), the quadratic term survives in the "
                        + "finite-offset profile. Shares in [0,1] keep both gap weights "
                        + "nonnegative and preserve the common leading singular coefficient."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "MovingCapWeakGap")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "FixedCapWeakGap")),
        ]));
}
