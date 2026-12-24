using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class JointCappedMeasureCutoffDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/JointCappedMeasureCutoff";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A cutoff gives the exact fixed-slope cost for a compact capped measure pair.",
        H("The fixed-slope cost for a finite cap measure"),
        Blocks(Describe.Lean(
            DescribeId.Create("exists-fixed-slope-cutoff"),
            DeclarationHandle.Create(Gid + ".exists_fixed_slope_cutoff"),
            H("An attained weighted cutoff"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "On a nonempty compact real carrier, subtract the slope times time from "
                    + "the continuous readout. The deficit is the difference between the "
                    + "maximum of that corrected readout and its value at each time.")),
                Paragraph(Text(
                    "With a finite supported cap and a nonnegative budget, the fixed-slope "
                    + "maximum equals the minimum over nonnegative cutoffs of half the "
                    + "budget times the cutoff plus the cap integral of the excess deficit. "
                    + "There is a cutoff whose strict upper tail has mass at most half the "
                    + "budget. At a positive cutoff the closed upper tail covers that mass.")),
                Paragraph(Text(
                    "Use the cap on the strict upper tail and a fraction of its restriction "
                    + "to the cutoff level. At zero cutoff the strict tail alone suffices. "
                    + "Place the same mass at a maximizer of the corrected readout. This "
                    + "constructs an admissible pair attaining the scalar bound."))),
            DescribeRole.Theorem))));
}
