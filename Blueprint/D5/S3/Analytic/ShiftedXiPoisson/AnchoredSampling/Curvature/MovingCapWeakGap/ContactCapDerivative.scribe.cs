using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap;

internal sealed class ContactCapDerivativeDocument : IScribeDocumentDefinition
{
    private const string Moving =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Derivative of the moving-cap Hessian value",
        H("Differentiating the attained minimum in the cap offset"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("moving-cap-hessian-value-derivative"),
                DeclarationHandle.Create(Moving + "ContactCapDerivative.moving_cap_hessian_value_derivative"),
                H("Local derivative at every minimizing depth pair"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                          "At a radial root ρ take c(W)=ρ/(1−tW) and weights (1,0,t⁵). "
                        + "The directional Hessian infimum Q(t,W) is taken over depths "
                        + "0<u<v≤1 and Euclidean unit directions. With A the anchor scale "
                        + "coefficient and B the leading gap at (ρ,1), let k=(3B/(2A))^(1/5). "
                        + "For t>0 near (0,k) the infimum is attained and all minimizers "
                        + "have one depth pair.")),
                    Paragraph(Text(
                          "For fixed t in this range, the derivative of Q in W equals "
                        + "5t D₀(ρ,1)/(1−tW)⁶ plus t² times the W partial derivative of the "
                        + "same-cap reduced profile evaluated at the scaled minimizing "
                        + "depths. Here D₀(c,m) is the diagonal curvature, and the partial "
                        + "derivative holds the two scaled depth coordinates fixed. "
                        + "The derivative with respect to c is the offset derivative multiplied "
                        + "by ρ/(tc²), from W=(1−ρ/c)/t. Both derivatives are two-sided at "
                        + "the contact threshold.")),
                    Paragraph(Text(
                          "The minimizing depths lie in a common compact subset of the "
                        + "half-space r≤q. Strict convexity gives a unique minimizer on "
                        + "that subset. The minimizer varies continuously by compactness "
                        + "and joint continuity of the profile. The competing minimizing "
                        + "points at nearby offsets bound the change in value from both "
                        + "sides, and the profile derivative is continuous in offset and "
                        + "depth. The baseline curvature differentiates explicitly because "
                        + "c(W)(1−tW)=ρ."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactCurve")),
            DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactDeficit")),
            DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactMultiplier")),
            DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactProfile"))
        ]));
}
