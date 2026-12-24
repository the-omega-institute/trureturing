using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap;

internal sealed class ContactSlopeDocument : IScribeDocumentDefinition
{
    private const string Curvature =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Slope of the moving upper-depth contact threshold",
        H("First-order motion at the radial threshold"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("stationary-gradient-time-jet"),
                DeclarationHandle.Create(Curvature + "MovingCapWeakGap/ContactSlope.stationary_gradient_time_jet"),
                H("Time derivative of the gradient on the zero-time stationary line"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For radial parameter ρ in (0,1) and positive balanced depth k, the time derivative of the gradient at the fixed depth pair (k,w) has components 10Akw and k²α+γ/k³. Here α=7A−ρA′ and γ=2b−ρb′, with the cap derivatives taken at mean depth one. Balance means 2Ak⁵=3b. The second component is independent of the offset w."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("moving-cap-contact-slope"),
                DeclarationHandle.Create(Curvature + "MovingCapWeakGap/ContactSlope.moving_cap_contact_slope"),
                H("Exact derivative and interior side at the nominal offset"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                          "At a root ρ of the radial numerator, set A=anchorScaleCoefficient(ρ,1), "
                        + "b=leadingGap(ρ,1), D=radialCoefficient(ρ,ρ,1), and k=(3b/(2A))^(1/5). "
                        + "Write Aₘ and bₘ for the derivatives of the first two coefficients in "
                        + "mean depth at cap ρ and mean depth one.")),
                    Paragraph(Text(
                          "With cap c=ρ/(1−tW) and weights (1,0,t⁵), the joint Hessian has a unique "
                        + "optimal depth pair and precisely two opposite optimal unit directions "
                        + "there for small positive t and W near k. Its upper depth is one exactly "
                        + "when W≤W⋆(t). The C² threshold satisfies W⋆(0)=k and "
                        + "W⋆′(0)=−k²−(k²Aₘ+bₘ/k³)/(2D)<0. Thus W⋆(t)<k for sufficiently small "
                        + "positive t, and the optimum at W=k has upper depth strictly below one.")),
                    Paragraph(Text(
                          "In the reduced coordinates (r,q), the outer regularized residue has "
                        + "zero first derivative in the depth gap at zero. The direction correction "
                        + "also has zero time derivative there. Differentiating the reduced profile "
                        + "in time and using symmetry of the second derivative gives the time "
                        + "derivative of the depth gradient at (t,W,r,q)=(0,k,k,k). Its components "
                        + "are 10Ak² and −k²Aₘ−bₘ/k³.")),
                    Paragraph(Text(
                          "Along contact, q=r. The depth block of the derivative of the gradient "
                        + "is diag(10A,2D), and the offset derivative is (0,−2D). The first "
                        + "stationary equation gives r′(0)=−k². The second gives W⋆′(0). "
                        + "The root bracket places ρ in [4/5,5/6], on which the polynomial "
                        + "obtained by clearing the positive denominators of "
                        + "2D+Aₘ+(2A/3)bₘ/b is strictly positive.")),
                    Paragraph(Text(
                          "Localization places global minimizers in the neighborhood where the "
                        + "reduced depth objective is strictly convex. Exact direction reduction "
                        + "transfers their optimality to that objective with q≥r. The affine "
                        + "constraint is active exactly when the unconstrained stationary branch "
                        + "lies on or beyond the boundary."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "MovingCapWeakGap/ContactCurve")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "MovingCapWeakGap/ContactProfile")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "BoundaryDepthOptimization")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "FixedCapAnchorRadial"))
        ]));
}
