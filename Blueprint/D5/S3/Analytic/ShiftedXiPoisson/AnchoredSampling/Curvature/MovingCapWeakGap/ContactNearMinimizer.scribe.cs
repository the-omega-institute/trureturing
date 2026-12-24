using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap;

internal sealed class ContactNearMinimizerDocument : IScribeDocumentDefinition
{
    private const string Moving =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Depth error from actual Hessian excess near moving-cap contact",
        H("Error about the attained minimizing depths at fixed scale"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("moving-cap-near-minimum-depth-error"),
                DeclarationHandle.Create(Moving + "ContactNearMinimizer.moving_cap_near_minimum_depth_error"),
                H("Quadratic growth and the contact multiplier"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                          "At the radial root ρ take c=ρ/(1−tW) and weights (1,0,t⁵). "
                        + "Write z⋆=(r⋆,q⋆) for the scaled half-gap and mean deficit of an "
                        + "actual minimizing sample, μ for its contact multiplier, and Q "
                        + "for the joint Hessian infimum. Feasible scaled depths satisfy r≤q.")),
                    Paragraph(Text(
                          "For each η>0 there is a fixed neighborhood of (k,k) in which the "
                        + "Hessian value minimized over unit directions at each feasible pair "
                        + "is attained. The excess above Q divided by t² equals "
                        + "μ(q−r)+5A(r−r⋆)²+D(q−q⋆)² up to η times the sum of the two "
                        + "squared depth errors. The estimate is uniform for (t,W) near (0,k) "
                        + "with t>0. A and D are the anchor and radial coefficients at the root.")),
                    Paragraph(Text(
                          "An independent positive threshold on (H−Q)/t² places any feasible "
                        + "sample of value H in the same depth neighborhood. Comparing its "
                        + "direction with the pointwise minimum bounds the excess below by "
                        + "μ(q−r)+(5A−η)(r−r⋆)²+(D−η)(q−q⋆)². Complementarity "
                        + "gives the linear term and the limiting depth Hessian gives the quadratic "
                        + "terms. Choosing η below the two positive coefficients gives direct "
                        + "depth error control in terms of the sample's Hessian excess."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactCurve")),
            DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactDeficit")),
            DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactMultiplier")),
            DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactProfile")),
            DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactValueLoss"))
        ]));
}
