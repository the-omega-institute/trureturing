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
                        + "minimize the directional Hessian over normalized depths "
                        + "0<u<v≤1 and Euclidean unit directions. Write A=A(ρ,1) for the "
                        + "anchor scale coefficient, D=D(ρ,ρ,1) for the radial coefficient "
                        + "and B for the leading gap at (ρ,1). Then k=(3B/(2A))^(1/5).")),
                    Paragraph(Text(
                          "The stationary depth pair s is C² at (0,k) with s(0,k)=(k,k). "
                        + "Near that base point and depth pair, vanishing gradient of "
                        + "the same-cap reduced profile is equivalent to equality of "
                        + "the depth pair with s. The C² threshold has W⋆(0)=k and "
                        + "W⋆′(0) given by the moving-cap contact slope. For small "
                        + "positive t and nearby W, a global minimum is attained, all "
                        + "global minimizers have the same depth pair, and its upper "
                        + "depth equals one exactly when W≤W⋆(t).")),
                    Paragraph(Text(
                          "Write z for the scaled half-gap and mean deficit of a global "
                        + "minimizer, d⋆=max(0,W⋆(t)−W), and b=(−D,5A)/(5A+D). "
                        + "For each ε>0, near (t,W)=(0,k) with t>0, the sup norm of "
                        + "z−s−d⋆b is at most εd⋆. At and above the threshold the "
                        + "scaled depths equal the stationary pair. If (W(t)−k)/t tends "
                        + "to λ as t decreases to zero through positive values, the "
                        + "scaled displacement (z−s)/t tends to max(0,W⋆′(0)−λ)b "
                        + "for every selection that eventually attains the minimum.")),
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
