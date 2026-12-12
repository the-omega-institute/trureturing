using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature;

internal sealed class FixedCapAnchorRadialDocument : IScribeDocumentDefinition
{
    private const string Curvature =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Minimize the fixed-cap anchor curvature along the diagonal",
        H("Fixed-cap anchor curvature along colliding depths"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("fixed-cap-anchor-radial-threshold"),
                DeclarationHandle.Create(Curvature + "FixedCapAnchorRadial.fixed_cap_anchor_radial_threshold"),
                H("Radial minimum and legal samples below the corner value"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Give the normalized cost unit anchor weight and zero inner and outer weights. "
                        + "For mean depth m > 0 with c m < 1, extend this cost to the colliding pair (m,m). "
                        + "Write q_c(m) for its second directional derivative along (1,−1)/√2. "
                        + "Its value is (8−7cm+6(cm)²)/(2(1−cm)m⁵). Its derivative in m is "
                        + "−P(cm)/(2(1−cm)²m⁶), where P(x)=40−76x+53x²−24x³.")),
                    Paragraph(Text(
                        "The polynomial P has a unique real root ρ in (0.82224,0.82225). "
                        + "For every fixed 0<c<1 the unique minimum of q_c on 0<m≤1 is at "
                        + "m=min(1,ρ/c). If c>ρ, there are legal depths 0<u<v≤1 whose "
                        + "anti-diagonal directional Hessian is strictly below q_c(1).")),
                    Paragraph(Text(
                        "Even for c=1/2, the fixed-mean diagonal value need not bound the curvature "
                        + "of separated nodes at the same mean. At (u,v)=(1/2,1) and direction "
                        + "(−7/25,24/25), the Hessian is strictly below q_(1/2)(3/4). "
                        + "The minimum above is over diagonal depths in the specified direction.")),
                    Paragraph(Text(
                        "Along the anti-diagonal line, symmetry leaves an even rational function "
                        + "with nonzero denominator at the base point. Differentiating twice gives "
                        + "the value formula. The sign of the radial derivative follows from the strictly "
                        + "decreasing cubic. Smoothness near an interior colliding pair transfers the "
                        + "strict improvement to separated nodes."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "WeightedCappedLimit")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "PureAnchorCurvatureLimit")),
        ]));
}
