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
                          "Fix a root ρ of the anchor radial numerator. Let A be the anchor scale "
                        + "coefficient at (ρ,1), D the radial coefficient at (ρ,ρ,1), and "
                        + "k the positive fifth root of 3 leadingGap(ρ,1)/(2A). Let G₀ be "
                        + "jointSeparation(ρ,(0,k,k)), the positive limiting difference between "
                        + "the mean and half-gap direction diagonals.")),
                    Paragraph(Text(
                          "For each η>0 there exist R,α>0. For (t,W) in a neighborhood of (0,k) "
                        + "with t>0, set c=ρ/(1−tW) and use weights (1,0,t⁵). The feasible "
                        + "samples have unscaled depths 0<u<v≤1 and directions d=(d₁,d₂) with "
                        + "d₁²+d₂²=1. Write H for their Hessian value and Q for its infimum. "
                        + "An attaining sample has scaled depths z⋆=(r⋆,q⋆) and unit direction d⋆. "
                        + "For any sample, scaled depths are r=(v−u)/(2t), q=(1−(u+v)/2)/t. "
                        + "The contact multiplier μ is the q component of the gradient of the "
                        + "reduced moving profile at z⋆. It satisfies μ≥0 and μ(r⋆−q⋆)=0.")),
                    Paragraph(Text(
                          "For every z=(r,q) with max(|r−k|,|q−k|)<R and r≤q and every unit d, "
                        + "the reconstructed sample with depths (1−t(q+r),1−t(q−r)) and "
                        + "direction d is feasible. Its normalized excess (H−Q)/t² differs "
                        + "from μ(q−r)+5A(r−r⋆)²+D(q−q⋆)²+G₀b² by at most "
                        + "η((r−r⋆)²+(q−q⋆)²+b²), where b=det(d⋆,d)/t. Every feasible "
                        + "sample with H<Q+αt² has scaled depths in the same open ball "
                        + "and satisfies the same estimate.")),
                    Paragraph(Text(
                          "At fixed depths the directional excess is the spectral gap times the "
                        + "squared sine to the pointwise minimizing line. With a consistent "
                        + "orientation of the reference direction, the raw determinant against d "
                        + "changes by at most a constant times t² times the depth displacement. "
                        + "The determinant divided by t therefore changes by at most a constant "
                        + "times t times that displacement. This bound and the convergence of the "
                        + "spectral gap to G₀ justify replacing the pointwise minimizing line by "
                        + "the line at the actual minimizing depths."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactProfile")),
            DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactNearMinimizer")),
            DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactCurve"))
        ]));
}
