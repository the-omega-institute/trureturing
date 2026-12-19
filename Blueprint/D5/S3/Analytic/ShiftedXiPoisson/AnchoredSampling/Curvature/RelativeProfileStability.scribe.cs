using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature;

internal sealed class RelativeProfileStabilityDocument : IScribeDocumentDefinition
{
    private const string Curvature =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sharp relative stability of the moving-cap profile",
        H("Relative error of the scalar half-gap"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("sharp-relative-profile-stability"),
                DeclarationHandle.Create(Curvature + "RelativeProfileStability.sharp_relative_profile_stability"),
                H("Relative profile excess and its sharp coefficient"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For positive A, b and D, let z(w)>0 minimize the centered "
                        + "profile F_w(y)=Ay²+b/y³+D((y−w)₊²−(−w)₊²) on y>0. "
                        + "Write P(w)=F_w(z(w))>0. With r=y/z(w) and "
                        + "e=(F_w(y)−P(w))/P(w), every real w and positive trial y "
                        + "satisfy e≥(r⁻³+3r−4)/4 and (r−1)²≤(16/9)e(1+e).")),
                    Paragraph(Text(
                        "The inverse-cube tangent residual equals (b/z³)(r⁻³+3r−4). "
                        + "The other tangent residuals are nonnegative. The stationary "
                        + "equation and the radial value bound give P(w)≤4b/z³.")),
                    Paragraph(Text(
                        "The quadratic coefficient A supplies coercivity and the positive "
                        + "reference minimum used to normalize excess. If b=0 at w=0, "
                        + "the infimum over y>0 is zero and is unattained. The coefficient "
                        + "D controls the moving radial penalty. At D=0 the profile is "
                        + "independent of w, and the relative excess at r=2 is 29/20 for "
                        + "every offset. The subcritical limiting value 17/32 uses D>0.")),
                    Paragraph(Text(
                        "For each fixed r>0 the relative excess at y=rz(w) tends to "
                        + "(r⁻³+3r−4)/4 as w tends to negative infinity. The quadratic "
                        + "correction divided by b/z³ vanishes. Any fixed r≠1 gives sharpness. "
                        + "A finite-scale bound for the Hessian samples also requires an error "
                        + "estimate comparing the actual Hessian with this scalar profile."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "AllPathWeakGap")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "ProfileHalfGap")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "AllPathSampleLocalization")),
        ]));
}
