using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap;

internal sealed class ContactJointDirectionDocument : IScribeDocumentDefinition
{
    private const string Moving =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Joint depth and angle error near moving-cap contact",
        H("Hessian excess above the attained minimum"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("moving-cap-joint-depth-direction-error"),
                DeclarationHandle.Create(Moving + "ContactJointDirection.moving_cap_joint_depth_direction_error"),
                H("The error at the attained minimizing line"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                          "At a radial root ρ use the cap c=ρ/(1−tW) and weights (1,0,t⁵). "
                        + "For each η>0 there are fixed positive R and α. For (t,W) near (0,k) "
                        + "with t>0 let (z⋆,d⋆) be an actual optimizer with joint infimum Q. "
                        + "Write z⋆=(r⋆,q⋆) for its scaled depths and μ for the contact multiplier. "
                        + "It satisfies μ≥0 and μ(r⋆−q⋆)=0.")),
                    Paragraph(Text(
                          "For scaled depths z=(r,q) within R of (k,k) with r≤q and any unit "
                        + "direction d, let H be the actual Hessian value. Its normalized excess "
                        + "(H−Q)/t² differs from μ(q−r)+5A(r−r⋆)²+D(q−q⋆)²+G₀b² by at most "
                        + "η((r−r⋆)²+(q−q⋆)²+b²), where b=det(d⋆,d)/t. Here G₀ is the "
                        + "positive zero-scale directional diagonal separation at contact, "
                        + "and A,D are the anchor and radial coefficients.")),
                    Paragraph(Text(
                          "Every feasible sample with H<Q+αt² has scaled depths in this "
                        + "neighborhood and satisfies the same estimate. At fixed depths the "
                        + "directional excess is the spectral gap times the squared sine to "
                        + "the pointwise minimizing line. The signed angular coordinate changes "
                        + "by at most a constant times t² times the depth displacement when the "
                        + "reference line is moved to the actual minimizing depths. This bound "
                        + "and continuity of the spectral gap absorb the change of reference line "
                        + "in the stated error."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactProfile")),
            DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactNearMinimizer")),
            DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactCurve"))
        ]));
}
