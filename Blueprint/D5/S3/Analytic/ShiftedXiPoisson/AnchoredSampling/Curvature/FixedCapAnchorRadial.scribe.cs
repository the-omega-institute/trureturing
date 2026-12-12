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
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("fixed-cap-anchor-global-infimum"),
                DeclarationHandle.Create(Curvature + "FixedCapAnchorRadial.fixed_cap_anchor_global_infimum"),
                H("Sharp curvature infimum over all separated samples"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For every cap 0<c<1, take the pure-anchor Hessian at all depths 0<u<v≤1 "
                        + "and in all Euclidean unit directions. Its infimum is q_c(min(1,ρ/c)), "
                        + "where ρ is the unique root of P in the preceding result. Every separated "
                        + "sample has strictly larger curvature.")),
                    Paragraph(Text(
                        "Use mean depth and half the separation as coordinates. The Euclidean squared "
                        + "length of a direction is twice the sum of its squared increments in these "
                        + "coordinates, so subtract twice the curvature bound from both Hessian "
                        + "diagonal entries. The shifted gap entry is strictly "
                        + "positive by comparison with the radial minimum. For the determinant, "
                        + "clear its positive denominators and substitute ratios of nonnegative "
                        + "variables. For c<ρ use c=ρr/(1+r). For c≥ρ split at cm=ρ, with m "
                        + "the mean depth. Reduction by the cubic for ρ and rational interval bounds "
                        + "certify the coefficient signs. The strict principal minors give the "
                        + "lower bound in every unit direction.")),
                    Paragraph(Text(
                        "Approach the repeated depth m=min(1,ρ/c) along (m−2h,m−h) with h decreasing "
                        + "to zero, using the unit anti-diagonal direction. Continuity yields the "
                        + "sharp value even when the optimal repeated depth lies at the boundary m=1."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "WeightedCappedLimit")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "PureAnchorCurvatureLimit")),
        ]));
}
