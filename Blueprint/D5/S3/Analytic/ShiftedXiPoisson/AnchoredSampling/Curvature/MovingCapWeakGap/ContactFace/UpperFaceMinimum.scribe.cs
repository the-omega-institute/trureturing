using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap
    .ContactFace;

internal sealed class UpperFaceMinimumDocument : IScribeDocumentDefinition
{
    private const string Contact =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The even energy on the upper cap face",
        H("Minimum above the contact curve"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("moving-cap-upper-face-minimum"),
                DeclarationHandle.Create(Contact + "ContactFace/UpperFaceMinimum.moving_cap_upper_face_minimum"),
                H("Unique local minimum and finite-scale rate"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                          "Fix ρ with anchorRadialNumerator(ρ)=0. Write H=5A and D for the positive "
                        + "quadratic weights. The local contact curve W⋆ is C² at zero with W⋆(0)=k. "
                        + "There are R, δ>0 and C≥0 depending only on ρ. For 0<t<δ and "
                        + "|W−k|<δ, the capped Hessian attains its infimum, with a common "
                        + "attaining depth whose upper coordinate equals one precisely "
                        + "when W≤W⋆(t). Above the contact curve, put d=W−W⋆(t)>0 and let x be the "
                        + "scaled attaining depth. The normalized reference-direction excess "
                        + "E(r)=normalizedReferenceExcess(ρ,W,(t,x,(r,r))) has a unique "
                        + "minimum over [k−R,k+R], at r⋆∈(k−R,k+R).")),
                    Paragraph(Text(
                          "The displacement from (Hx₁+Dx₂)/(H+D) is bounded by "
                        + "C(t+|W−k|)d, and the difference between E(r⋆)/d² and HD/(H+D) "
                        + "is bounded by C(t+|W−k|).")),
                    Paragraph(Text(
                          "At the reference sample, the squared axis contrast and its first "
                        + "derivative in the sample coordinates are zero. Along the face the derivative is strictly increasing in a "
                        + "uniform neighborhood and has opposite signs at x₁ and x₂. Its zero "
                        + "gives the displacement bound. The value estimate compares the actual "
                        + "minimum and the weighted projection against the same quadratic, then "
                        + "uses the finite-scale estimate of the attaining depth gap.")),
                    Paragraph(Text(
                          "The minimum controls when the even energy can reach the upper cap "
                        + "face. The angular slices also depend on the mixed coefficient."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Contact + "ContactDeficit")),
            DocumentEdge.Dependency.Create(GidRef.Create(Contact + "ContactBranchActiveRate")),
            DocumentEdge.Dependency.Create(GidRef.Create(Contact + "ContactCurve"))
        ]));
}
