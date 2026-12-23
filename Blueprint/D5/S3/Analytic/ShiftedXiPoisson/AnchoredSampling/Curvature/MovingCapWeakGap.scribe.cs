using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature;

internal sealed class MovingCapWeakGapDocument : IScribeDocumentDefinition
{
    private const string Curvature =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Determine the curvature correction as the cap moves through the radial threshold",
        H("Weak-gap asymptotics at a moving cap"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("moving-cap-weak-gap-asymptotic"),
                DeclarationHandle.Create(Curvature + "MovingCapWeakGap.moving_cap_weak_gap_asymptotic"),
                H("The curvature limit across the radial threshold"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let ρ solve 40 − 76ρ + 53ρ² − 24ρ³ = 0 and let t decrease to zero. "
                        + "The root is unique and lies in (0,1). Suppose (1 − ρ/c(t))/t tends "
                        + "to a finite real w. This implies c(t) tends to ρ. "
                        + "Use unit anchor weight and split total gap weight t⁵ into shares "
                        + "s(t) and 1 − s(t), with s(t) eventually in [0,1]. "
                        + "Let Q(t) be the infimum of the normalized directional Hessian "
                        + "over 0 < u < v ≤ 1 and Euclidean unit directions.")),
                    Paragraph(Text(
                        "Subtract the pure-anchor infimum at the same cap c(t), attained in "
                        + "the repeated-depth extension at mean min(1, ρ/c(t)). Divide the "
                        + "difference by t². The limit is the infimum over y > 0 of "
                        + "A y² + b/y³ + D((y − w)₊² − (−w)₊²), where "
                        + "A = (30ρ² − 33ρ + 36)/(1 − ρ), "
                        + "b = (ρ² − 2ρ + 4)/(4(2 − ρ)(1 − ρ)), and "
                        + "D = ρ(76 − 106ρ + 72ρ²)/(4(1 − ρ)²).")),
                    Paragraph(Text(
                        "The localized Hessian has a Schur lower bound with quadratic "
                        + "half-gap coefficient approaching A. Multiplication by the cube of "
                        + "the half-gap extends both singular gap Hessians continuously in "
                        + "cap, depths and direction and gives the same value b at the "
                        + "limiting anti-diagonal unit directions.")),
                    Paragraph(Text(
                        "Writing the half-gap as ty and the mean as 1 − tr gives r ≥ y. "
                        + "Minimizing the squared distance to the free anchor mean gives "
                        + "r = max(y,w). The subtracted term D(−w)₊² accounts for the moving "
                        + "pure-anchor baseline. A uniform inequality for the positive part "
                        + "controls the lower bound even when the rescaled half-gap is unbounded. "
                        + "The trial uses mean 1 − t max(y,(1 − ρ/c(t))/t) and the "
                        + "anti-diagonal direction.")),
                    Paragraph(Text(
                        "At w = 0 the profile is (A + D)y² + b/y³. For "
                        + "w ≥ (3b/(2A))^(1/5), the minimizer of A y² + b/y³ lies in "
                        + "the region where the radial term vanishes."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "FixedCapWeakGap")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "FixedCapAnchorRadial")),
        ]));
}
