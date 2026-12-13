using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap;

internal sealed class ContactDisplacementDocument : IScribeDocumentDefinition
{
    private const string Moving =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Displacement of minimizing depths at moving-cap contact",
        H("Weighted projection of the stationary depths"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("moving-cap-contact-displacement"),
                DeclarationHandle.Create(Moving + "ContactDisplacement.moving_cap_contact_displacement"),
                H("Uniform optimizer displacement and its critical-window limit"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                          "At the radial root ρ with cap c=ρ/(1−tW) and weights (1,0,t⁵), "
                        + "let s be the locally unique stationary pair of the same-cap reduced "
                        + "profile. Let z be the scaled half-gap and mean deficit from any "
                        + "global minimizing Hessian pair. Write d⋆=max(0,W⋆(t)−W) and "
                        + "b=(−D,5A)/(5A+D), where A=A(ρ,1) and D=D(ρ,ρ,1).")),
                    Paragraph(Text(
                          "The C² threshold has W⋆(0)=k and the derivative given by the "
                        + "moving-cap contact slope. For small positive t and nearby W, "
                        + "all global minimizers have the same attained depth pair, with "
                        + "upper depth equal to one exactly when W≤W⋆(t).")),
                    Paragraph(Text(
                          "For each ε>0, near (t,W)=(0,k) with t>0, the sup norm of "
                        + "z−s−d⋆b is at most εd⋆. Thus at and above the threshold the "
                        + "scaled depths equal the stationary pair. Along a path with "
                        + "(W(t)−k)/t tending to λ, the scaled displacement (z−s)/t "
                        + "tends to max(0,W⋆′(0)−λ)b for any selection of minimizers.")),
                    Paragraph(Text(
                          "The weighted projection of s onto r≤q is P=s+db, with "
                        + "d=max(0,rₛ−qₛ). For a feasible point, the quadratic excess "
                        + "above the projection cost is at least the quadratic distance "
                        + "to P. The relative Taylor estimates at z and P and the minimizing "
                        + "property of z bound that distance by an arbitrarily small "
                        + "multiple of d². The transverse derivative at contact then "
                        + "replaces d by d⋆ in the optimizer estimate."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactCurve")),
            DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactDeficit")),
            DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactSlope")),
            DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactValueLoss"))
        ]));
}
