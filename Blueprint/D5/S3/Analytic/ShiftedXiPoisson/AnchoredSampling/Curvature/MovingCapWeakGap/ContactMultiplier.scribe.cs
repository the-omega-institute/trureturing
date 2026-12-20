using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap;

internal sealed class ContactMultiplierDocument : IScribeDocumentDefinition
{
    private const string Moving =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Contact multiplier and local value sensitivity",
        H("First variation at the minimizing depths"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("moving-cap-contact-multiplier"),
                DeclarationHandle.Create(Moving + "ContactMultiplier.moving_cap_contact_multiplier"),
                H("Multiplier and derivative under a fixed-profile relaxation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                          "At the radial root ρ use weights (1,0,t⁵) and cap c=ρ/(1−tW). "
                        + "Write A=A(ρ,1) for the anchor scale coefficient, D=D(ρ,ρ,1) "
                        + "for the radial coefficient, and B for the leading gap at (ρ,1). "
                        + "Set k=(3B/(2A))^(1/5) and C=5AD/(5A+D). The contact threshold "
                        + "W⋆ is C² at zero and W⋆(0)=k. For small positive t and nearby W, "
                        + "a global Hessian minimum is attained. All minimizers share one "
                        + "depth pair and its upper depth is one exactly when W≤W⋆(t).")),
                    Paragraph(Text(
                          "Let F be the reduced profile at that cap and let z=(r,q) "
                        + "be the scaled half-gap and mean deficit of a global minimizer. "
                        + "The depth gradient at z is (−μ,μ), with μ≥0 and μ(r−q)=0. "
                        + "For each ε>0, on a sufficiently small neighborhood of (0,k) "
                        + "with t>0, the multiplier differs from 2C max(0,W⋆(t)−W) by at "
                        + "most ε max(0,W⋆(t)−W). The gradient estimate uses the displacement "
                        + "from the stationary pair and the limiting depth Hessian "
                        + "diag(10A,2D).")),
                    Paragraph(Text(
                          "There is a fixed open ball around (k,k) in which the profile "
                        + "is minimized under r−q≤u. For each fixed (t,W), its local "
                        + "infimum V satisfies V(0)=F(z) and V′(0)=−μ. This derivative "
                        + "varies only the affine constraint, with the cap and the profile "
                        + "held fixed. The convex supporting plane bounds V(u) from "
                        + "below by F(z)−μu. The feasible point z+u(1,0) gives an upper "
                        + "bound with the same first-order term for both signs of u."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactCurve")),
            DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactDeficit")),
            DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactDisplacement")),
            DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactProfile"))
        ]));
}
