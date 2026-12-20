using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap;

internal sealed class SignedJointDistributionDocument : IScribeDocumentDefinition
{
    private const string Moving =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Joint conditional law for the depth pair and signed direction",
        H("The joint law at moving-cap contact"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("moving-cap-signed-joint-distribution"),
                DeclarationHandle.Create(Moving + "SignedJointDistribution.moving_cap_signed_joint_distribution"),
                H("Joint conditional sampling near the attained minimum"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                          "Let ρ solve 40−76ρ+53ρ²−24ρ³=0. Write α for the anchor scale "
                        + "coefficient at (ρ,1), L for the leading gap at (ρ,1), and "
                        + "k=(3L/(2α))^(1/5). At (t,W) use cap c=ρ/(1−tW) and weights (1,0,t⁵). "
                        + "Let H be the directional Hessian of the normalized cost at ordered depths "
                        + "0<u<v≤1 in a Euclidean unit direction d. Let Q be its infimum over "
                        + "these depths and directions.")),
                    Paragraph(Text(
                          "For each η>0 there are β>0 and a neighborhood of (0,k). At each "
                        + "point there with t>0, one attaining minimizer of value Q works for "
                        + "every 0<ε<β. Write (r⋆,q⋆) for its scaled depths and d⋆ for its unit "
                        + "direction. The multiplier μ is the q partial derivative of the reduced "
                        + "profile at (r⋆,q⋆). We have μ≥0, q⋆−r⋆≥0 and μ(q⋆−r⋆)=0.")),
                    Paragraph(Text(
                          "Use Lebesgue measure on 0<u<v≤1 times full-circle arc length and "
                        + "condition on H<Q+εt². Read each sample as (r,q,b), where "
                        + "r=(v−u)/(2t), q=(1−(u+v)/2)/t and b=det(d⋆,d)/t. The reference is "
                        + "Lebesgue measure restricted to r≤q and "
                        + "μ(q−r)+A(r−r⋆)²+D(q−q⋆)²+Gb²<ε. Here A=5α, D is the radial "
                        + "coefficient at (ρ,ρ,1), and G is the joint separation at (0,k,k) "
                        + "with radial parameter ρ. Both masses are positive and finite. The "
                        + "absolute difference of normalized probabilities is at most η for "
                        + "every Borel event in the three coordinates.")),
                    Paragraph(Text(
                          "At a supported angular coordinate |tb|<1, reflection θ↦π−θ preserves "
                        + "sin θ and gives the same restricted arc length on the two inverse branches. "
                        + "This works for measurable angular sections of joint events. The depth "
                        + "Jacobian and angular density bound the measures of all such cuts. The "
                        + "comparison sublevels give common lower and upper measures, and contraction "
                        + "controls the ratio of their masses. Thus probability control is uniform even "
                        + "when the mass of the conditioning set tends to zero."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactSlackDistribution")),
            DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactSublevelVolume"))
        ]));
}
