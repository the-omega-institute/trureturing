using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap;

internal sealed class ContactDeficitDocument : IScribeDocumentDefinition
{
    private const string Curvature =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Upper-depth deficit at moving-cap contact",
        H("Uniform growth across the threshold"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("moving-cap-contact-deficit"),
                DeclarationHandle.Create(
                    Curvature + "MovingCapWeakGap/ContactDeficit.moving_cap_contact_deficit"),
                H("Uniform deficit and the critical-window limit"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                          "At the radial root ρ, use c=ρ/(1−tW), weights (1,0,t⁵), and the "
                        + "threshold W⋆ with W⋆(0)=k and the derivative given by the contact slope theorem. "
                        + "The global infimum over capped unit directions is attained near (0,k) "
                        + "for positive t. For every ε∈(0,1), all minimizing upper depths v "
                        + "there satisfy (1−ε)t max(0,W−W⋆(t)) ≤ 1−v "
                        + "≤ (1+ε)t max(0,W−W⋆(t)) on a sufficiently small neighborhood.")),
                    Paragraph(Text(
                          "The quantitative feasible-face estimate gives the relative deficit bound "
                        + "after multiplication by t and restriction to a neighborhood where "
                        + "C(t+|W−k|)≤ε.")),
                    Paragraph(Text(
                          "Along any path with (W(t)−k)/t tending to λ as t decreases to zero, "
                        + "the normalized deficit (1−v)/t² tends to max(0,λ−W⋆′(0)). "
                        + "This applies to any selection of global minimizers along the path. "
                        + "The uniform estimate also covers W−W⋆(t)=o(t)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("moving-cap-contact-face-rate"),
                DeclarationHandle.Create(
                    Curvature + "MovingCapWeakGap/ContactDeficit.moving_cap_contact_face_rate"),
                H("Quantitative feasible-face estimate"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                          "At a radial root, the twice continuously differentiable contact curve "
                        + "W⋆ has the value and slope given by the contact slope theorem. Near "
                        + "(0,k), for positive t, the capped Hessian attains its infimum. All "
                        + "attaining depths agree and have upper depth one precisely when W≤W⋆(t). "
                        + "For every attaining scaled depth (r,q), there is a common C≥0 such that "
                        + "|q−r−max(0,W−W⋆(t))|≤C(t+|W−k|) max(0,W−W⋆(t)).")),
                    Paragraph(Text(
                          "Above the contact curve, the minimizing scaled depths are on the "
                        + "interior stationary branch. The zero-scale section (r,q)=(k,W) gives "
                        + "a transverse derivative of one for q−r. The gap vanishes on the curve, "
                        + "so the mean value theorem and local Lipschitz continuity of the derivative "
                        + "give the relative bound. Below or on the curve, both gap terms are zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("moving-reduced-minimizer"),
                DeclarationHandle.Create(
                    Curvature + "MovingCapWeakGap/ContactDeficit.moving_reduced_minimizer"),
                H("Local reduction of every global minimizer"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For each sufficiently small ball around (k,k), take parameters in a "
                    + "neighborhood of (0,k) that can depend on the radius, with t>0. The scaled "
                    + "depths of every global Hessian minimizer lie in the feasible part r≤q and minimize the "
                    + "reduced profile there. Adding the diagonal baseline to the reduced value "
                    + "multiplied by t² gives the attained global minimum."))),
                DescribeRole.Lemma)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "MovingCapWeakGap/ContactCurve")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "MovingCapWeakGap/ContactProfile")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "MovingCapWeakGap/ContactSlope"))
        ]));
}
