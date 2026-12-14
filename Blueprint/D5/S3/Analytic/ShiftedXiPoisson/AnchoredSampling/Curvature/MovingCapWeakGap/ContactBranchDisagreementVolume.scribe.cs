using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap;

internal sealed class ContactBranchDisagreementVolumeDocument : IScribeDocumentDefinition
{
    private const string Moving = "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Volume of angular branch disagreement in the moving-cap Hessian",
        H("Linear scale dependence at a fixed scaled threshold"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("moving-cap-contact-branch-disagreement-volume"),
                DeclarationHandle.Create(Moving +
                    "ContactBranchDisagreementVolume.moving_cap_contact_branch_disagreement_volume"),
                H("Two-sided bounds at fixed excess"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                          "Use the radial root, nominal offset W=k, moving cap and weights (1,0,t⁵). "
                        + "For each sufficiently small fixed ε>0, there are positive constants "
                        + "such that the volume of the symmetric difference of the two strict angular gates "
                        + "in |tb|<1 at Q+εt² lies between those constants times t, with Q the attained capped infimum. "
                        + "Every attaining reference direction works for all sufficiently small positive t.")),
                    Paragraph(Text(
                          "In the signed chart the common even term is quadratic in b. "
                        + "The odd term carries an additional factor of t after the Hessian gap is divided by t². "
                        + "Localization keeps feasible accepted depths in a bounded region where the "
                        + "normalized mixed term is bounded and the separation of diagonal terms is positive.")),
                    Paragraph(Text(
                          "A strictly feasible depth patch has its normalized reference excess below ε "
                        + "and its normalized mixed entry bounded away from zero. "
                        + "Each slice of this patch contains an interval with length bounded below by a positive "
                        + "constant times t. Integration in the depth coordinates gives the volume bounds.")),
                    Paragraph(Text(
                          "The volume is Lebesgue measure in the scaled depth and signed-angle coordinates. "
                        + "The constants and small-scale range may depend on ε. "
                        + "The leading coefficient of the volume as t tends to zero remains open."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ReflectedQuadraticSlice")),
         DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactBranchDisagreement")),
         DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactPrescribedBranchDisagreement")),
         DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactOptimizerInvariantLaw"))]));
}
