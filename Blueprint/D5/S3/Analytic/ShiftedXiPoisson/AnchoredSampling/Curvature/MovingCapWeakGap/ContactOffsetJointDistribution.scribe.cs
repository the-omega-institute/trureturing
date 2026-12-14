using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap;

internal sealed class ContactOffsetJointDistributionDocument : IScribeDocumentDefinition
{
    private const string Moving =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Signed joint law through moving-cap contact",
        H("The joint law at a finite scaled offset"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("contact-offset-reference-distance"),
                DeclarationHandle.Create(Moving + "ContactOffsetJointDistribution.contact_offset_reference_distance"),
                H("Exact change relative to the contact hemisphere"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                          "For a real signed offset c, set ℓ=2 max(−c,0) and δ=max(c,0). "
                        + "Let R(c) consist of (U,X,Y) with U≥−δ and ℓU+U²+X²+Y²<1. "
                        + "Its uniform probability law has a finite positive normalization. "
                        + "The domains grow with c, so for two offsets the maximum probability "
                        + "difference over Borel events is one minus the ratio of the smaller to the larger volume. "
                        + "The larger domain minus the smaller one attains this bound.")),
                    Paragraph(Text(
                          "For c≤0 put h=(√(ℓ²+4)−ℓ)/2. The volume is πh(3+h²)/6 "
                        + "and the distance from the hemisphere R(0) is 1−h(3+h²)/4. "
                        + "For c≥0 put m=min(c,1). Integrating the circular slices from "
                        + "−m to 1 gives volume π(2+3m−m³)/3 and distance "
                        + "(3m−m³)/(2+3m−m³). At c=0 the distance is zero. "
                        + "For c≥1 it is 1/2. The ratio of the distance to |c| tends "
                        + "to 3/2 from both sides of zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("moving-cap-contact-offset-joint-distribution"),
                DeclarationHandle.Create(
                    Moving + "ContactOffsetJointDistribution.moving_cap_contact_offset_joint_distribution"),
                H("The conditional sample law at a fixed scaled offset"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                          "Use the radial root ρ, the cap ρ/(1−tW), and weights (1,0,t⁵). "
                        + "Let Q be the attained infimum of the directional Hessian. "
                        + "Near (0,k), for t>0, its minimizers share a depth pair. The upper "
                        + "depth equals 1 precisely for W≤W⋆(t), where W⋆(0)=k and W⋆ is "
                        + "twice continuously differentiable at 0. Here k=(3L/(2α₀))^(1/5), where "
                        + "L and α₀ are the leading gap and anchor scale coefficient at (ρ,1).")),
                    Paragraph(Text(
                          "Set A to five times the anchor scale coefficient at (ρ,1), "
                        + "D to the radial coefficient at (ρ,ρ,1), C=A+D, and a=AD/C. "
                        + "Write x⋆=(r⋆,q⋆) for the scaled minimizing depths and s⋆=q⋆−r⋆. "
                        + "Condition ordered-depth Lebesgue measure times full-circle arc length "
                        + "on H<Q+εt². For ordered depths u,v put r=(v−u)/(2t) and "
                        + "q=(1−(u+v)/2)/t. For sample direction e and attaining direction e⋆ "
                        + "put b=det(e⋆,e)/t. In those coordinates read "
                        + "U=√(a/ε)(q−r−s⋆), "
                        + "X=√(C/ε)(A(r−r⋆)+D(q−q⋆))/C and Y=√(G/ε)b. "
                        + "Here G is the joint separation at (0,k,k) for radial parameter ρ.")),
                    Paragraph(Text(
                          "For a path with (t,W,ε) tending to (0,k,0), t and ε eventually positive, "
                        + "suppose (W−W⋆(t))/√ε tends to a finite real κ. For every η>0, "
                        + "eventually there is an attaining minimizer for which the conditional "
                        + "law in these coordinates differs by at most η on every Borel event "
                        + "from the uniform law on R(√a κ). The physical normalization is finite "
                        + "and positive. The affine chart pushes the moving reference forward "
                        + "to a constant multiple of Lebesgue measure restricted to the corresponding "
                        + "region. The absolute Jacobian is √(a/ε)√(C/ε)√(G/ε). "
                        + "The moving reference region is R(δ−ℓ/2), where δ=s⋆√(a/ε) "
                        + "and ℓ=μ/√(aε), with μ the contact multiplier. The multiplier and "
                        + "upper-depth deficit estimates give δ−ℓ/2→√a κ. Nesting and continuous "
                        + "positive volumes control the change to the fixed limiting region.")),
                    Paragraph(Text(
                          "When c<0, ℓ=−2c and Z=ℓU sends R(c) to Z≥0 with "
                        + "X²+Y²+Z+ℓ⁻²Z²<1, giving the strongly active reference coordinates."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactDeficit")),
            DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactMultiplier")),
            DocumentEdge.Dependency.Create(GidRef.Create(Moving + "SignedJointDistribution"))
        ]));
}
