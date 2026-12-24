using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class JointMomentLocalizationDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/JointMomentLocalization";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A threshold below a three-point defect yields a two-moment conserving witness.",
        H("Sharp lower witness near three support points"),
        Blocks(Describe.Lean(
            DescribeId.Create("exists-two-moment-pairing-gt"),
            DeclarationHandle.Create(Gid + ".exists_two_moment_pairing_gt"),
            H("Realizing a strict interpolation defect"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Take three strictly ordered points in the support of a finite real "
                    + "measure, a continuous readout and a positive budget. If half the "
                    + "absolute interpolation defect at the middle point exceeds d, an "
                    + "integrable signed weight pairs with the readout above the budget "
                    + "times d. Its products with time and with the readout are integrable. "
                    + "Its ordinary integral and time-weighted integral are both zero.")),
                Paragraph(Text(
                    "Each support point has positive-mass neighborhoods. Normalize their "
                    + "indicator weights and use the means of time and readout on each "
                    + "neighborhood. The strict interpolation inequality persists for close "
                    + "means. Choosing coefficients from the local time means cancels both "
                    + "moments exactly and respects the absolute-integral budget."))),
            DescribeRole.Theorem))));
}
