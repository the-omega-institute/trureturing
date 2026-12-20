using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class OneSidedSurvivalCorrectionDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/OneSidedSurvivalCorrection";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A correction with prescribed nonnegative mass can minimize the error at every threshold.",
        H("Optimal one-sided survival correction"),
        Blocks(Describe.Lean(
            DescribeId.Create("exists-optimal-cutoff"),
            DeclarationHandle.Create(Gid + ".exists_optimal_cutoff"),
            H("A single cutoff minimizes all threshold errors"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Let the finite correcting measure be carried by (0,c] and the finite residual "
                    + "measure by [c,∞), with c positive. The correcting density lies between zero "
                    + "and a fixed cap, and its integral must equal the residual mass. The residual "
                    + "mass is at most the cap times the mass of the correcting measure."),
                    Ref("D5/S3/Geometry/ProbabilityTransport/ReciprocalMomentCorrection")),
                Paragraph(Text(
                    "The correcting density takes the full cap above a cutoff, vanishes below "
                    + "it, and uses a value between zero and the cap at the cutoff itself. The "
                    + "upper quantile bounds put the prescribed mass between the strict and closed "
                    + "tail capacities. A partial fill at an atom then supplies the exact mass. "
                    + "Zero mass and full capacity admit the endpoint cutoffs.")),
                Paragraph(Text(
                    "For each increasing integrable test with integrable weighted reads, center "
                    + "the test at its value at the cutoff. The difference between the cutoff "
                    + "density and any competitor has the same weak sign as the centered test, "
                    + "and integrating the constant part cancels because both masses agree. "
                    + "For each nonnegative survival threshold, comparison at c places both "
                    + "corrections below the residual read. The cutoff thus minimizes absolute "
                    + "error simultaneously and also minimizes the supremum over thresholds."))),
            DescribeRole.Theorem))));
}
