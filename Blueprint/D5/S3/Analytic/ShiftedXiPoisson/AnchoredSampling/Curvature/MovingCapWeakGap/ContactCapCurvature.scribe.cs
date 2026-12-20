using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap;

internal sealed class ContactCapCurvatureDocument : IScribeDocumentDefinition
{
    private const string Moving =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Jump in the moving-cap Hessian value's second derivative",
        H("One-sided second derivatives at contact"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("moving-cap-curvature-jump-at-contact"),
                DeclarationHandle.Create(Moving + "ContactCapCurvature.moving_cap_curvature_jump_at_contact"),
                H("Positive curvature jump at each sufficiently small positive scale"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                          "At a radial root ρ, set c=ρ/(1−tW) and use weights (1,0,t⁵). "
                        + "The attained directional Hessian infimum is Q(t,W). The contact "
                        + "curve W⋆ is the local threshold below and at which every "
                        + "minimizing sample has upper normalized depth 1.")),
                    Paragraph(Text(
                          "At W=W⋆(t), let H be the depth Hessian of the reduced profile, "
                        + "with entries a,b,b,c in the two depth coordinates, and let v "
                        + "be the W derivative of the free stationary depth pair. "
                        + "For fixed sufficiently small t>0 the two one-sided derivatives "
                        + "of ∂WQ exist. The left derivative minus the right derivative is "
                        + "t² times (ac−b²)(v₁−v₂)²/(a+2b+c).")),
                    Paragraph(Text(
                          "The active diagonal branch and the free branch agree at contact. "
                        + "Differentiating the two stationarity equations and using the "
                        + "same depth Hessian gives the coefficient. The normalized jump "
                        + "tends to 10AD/(5A+D), where A is the anchor scale coefficient and "
                        + "D the radial coefficient. Both are evaluated at the radial root. "
                        + "The jump is positive at all sufficiently small positive scales."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("moving-cap-active-multiplier-rate"),
                DeclarationHandle.Create(Moving + "ContactCapCurvature.moving_cap_active_multiplier_rate"),
                H("Rate of the active contact multiplier"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                          "At a radial root, put H=5A and let D be the radial coefficient. "
                        + "The root cancels the first radial variation in the reduced profile. "
                        + "The positive center k=(3b/(2A))^(1/5), with b the leading gap "
                        + "coefficient, solves the zero-scale stationarity balance 2Ak⁵=3b. "
                        + "The twice continuously differentiable threshold satisfies W⋆(0)=k. "
                        + "At scale t with offset W⋆(t)−d, for sufficiently small "
                        + "positive t and d, the infimum is attained and every minimizing "
                        + "sample has upper depth 1. Its contact multiplier μ satisfies "
                        + "|μ/d−2HD/(H+D)|≤C(t+d) for a common constant C.")),
                    Paragraph(Text(
                          "At d=0 the active branch meets the free stationary depth pair, "
                        + "so μ vanishes. Differentiate the active stationarity equation "
                        + "in d and apply the mean-value theorem to the smooth multiplier. "
                        + "This bounds the normal linear term in the rescaled energy."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactCapDerivative")),
            DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactCurve")),
            DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactDeficit")),
            DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactMultiplier")),
            DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactProfile"))
        ]));
}
