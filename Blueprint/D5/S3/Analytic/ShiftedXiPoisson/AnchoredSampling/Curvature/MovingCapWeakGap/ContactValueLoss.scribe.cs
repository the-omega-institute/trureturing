using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap;

internal sealed class ContactValueLossDocument : IScribeDocumentDefinition
{
    private const string Moving =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Minimum Hessian value at moving-cap contact",
        H("Loss from the upper-depth constraint"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("moving-cap-contact-value-loss"),
                DeclarationHandle.Create(Moving + "ContactValueLoss.moving_cap_contact_value_loss"),
                H("Uniform value loss and its critical-window limit"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                          "At the radial root ρ, take c=ρ/(1−tW) and weights (1,0,t⁵). "
                        + "Let Q be the global minimum over capped depths and unit directions, "
                        + "and let Qstat be the diagonal baseline plus t² times the smooth "
                        + "reduced profile evaluated at its locally unique stationary branch. "
                        + "This evaluation uses the smooth extension even where the stationary "
                        + "depths violate the upper cap.")),
                    Paragraph(Text(
                          "The contact threshold satisfies W⋆(0)=k. Near (0,k) with t>0, "
                        + "every global minimizer has upper depth one exactly when W≤W⋆(t). "
                        + "For every ε∈(0,1), in a sufficiently small such neighborhood, "
                        + "Q−Qstat lies between (1−ε) and (1+ε) times Ct² max(0,W⋆(t)−W)², "
                        + "where C=5AD/(5A+D), A=A(ρ,1) is the anchor scale coefficient, "
                        + "and D=D(ρ,ρ,1) is the radial coefficient.")),
                    Paragraph(Text(
                          "Exact direction reduction transfers the global minimum to the local "
                        + "profile with feasible depths r≤q. At (t,W,r,q)=(0,k,k,k), the "
                        + "depth Hessian is diagonal with entries 10A and 2D. Continuity and "
                        + "positive definiteness bound the Taylor increment from the stationary "
                        + "branch by relative multiples of the corresponding quadratic form. "
                        + "The weighted projection onto r≤q costs C times the squared positive "
                        + "part of the constraint violation. The transverse derivative at "
                        + "contact converts this violation into the offset below W⋆ with "
                        + "arbitrarily small relative error.")),
                    Paragraph(Text(
                          "Along a path with (W(t)−k)/t tending to λ as t decreases to zero, "
                        + "(Q−Qstat)/t⁴ tends to C max(0,W⋆′(0)−λ)². "
                        + "The estimate includes equality at contact and implies zero loss "
                        + "on the side where the stationary branch is feasible."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactCurve")),
            DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactDeficit")),
            DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactSlope"))
        ]));
}
