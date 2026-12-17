using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap;

internal sealed class ContactPrescribedBranchDisagreementDocument : IScribeDocumentDefinition
{
    private const string Moving =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Prescribed thresholds for the moving-cap Hessian",
        H("When the two inverse angles give different decisions"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("moving-cap-contact-prescribed-branch-disagreement"),
                DeclarationHandle.Create(
                    Moving + "ContactPrescribedBranchDisagreement.moving_cap_contact_prescribed_branch_disagreement"),
                H("Positive-volume disagreement at a prescribed threshold"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                          "Fix the radial root and its contact split k, and set W=k. "
                        + "Use the moving cap and weights (1,0,t⁵). There are a positive β and "
                        + "a common small positive scale range for every unit reference direction. "
                        + "At any threshold strictly bracketed by two unit-direction Hessian values "
                        + "at one feasible depth, the two branch gates differ on a set of positive volume. "
                        + "The same conclusion holds at Q+εt² for every 0<ε<β.")),
                    Paragraph(Text(
                          "Move a bracketing depth into the strict interior while preserving both inequalities. "
                        + "At fixed cap the directional Hessian is real analytic in depth on a convex rational domain. "
                        + "The midpoint disagreement theorem supplies a nonzero reflection contrast, so analyticity "
                        + "gives another nonzero contrast in the open set of bracketing depths.")),
                    Paragraph(Text(
                          "In doubled angles the two branch values have opposite sine terms. "
                        + "A point on the upper unit semicircle separates any threshold strictly inside "
                        + "the spectral interval when the sine coefficient is nonzero. "
                        + "The strict crossing persists in an open neighborhood of the scaled depth and angle chart.")),
                    Paragraph(Text(
                          "The direction perpendicular to an attaining direction supplies the uniform upper "
                        + "bracket at the same depth. The lower bracket is the attained infimum Q. "
                        + "A quantitative lower bound on the disagreement volume remains open."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactBranchDisagreement")),
         DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactJointDirection"))]));
}
