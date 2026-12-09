using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Asymptotics;

internal sealed class MeasurementShellAveragingDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Analytic/Asymptotics/MeasurementShellAveraging";
    private const string Digest = "Gaussian radial and angular integrals certify negative averaged energy for a measurement shell.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Gid, Digest, "evidence-not-specified-by-formal-manifest"),
        H("Averaged energy of a Gaussian measurement shell"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("gaussian-measurement-shell-negative"),
                DeclarationHandle.Create(Gid + ".gaussian_measurement_shell_negative"),
                H("Together the bulk and shell integrals have a strictly negative upper bound"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The linearized static source uses two Gaussian packets of width 1/20 "
                        + "with separation parameter L and equal Born weights. The chosen Minkowski ray "
                        + "has impact 3/10 and crosses at radius 1/2. Its normalized integral "
                        + "is the ordinary column plus the density and pressure terms of the shell.")),
                    Paragraph(Text(
                        "Integrating a quadratic lower bound on a shorter interval controls "
                        + "the radial Gaussian mass. Pointwise comparison controls the angular "
                        + "correction by that mass. The distant-packet factor and the bulk column "
                        + "give an analytic comparison for all L and a uniform bound when 199L²≥32.")),
                    Paragraph(Text(
                        "For 199L²≥32 the total divided by the common positive density scale "
                        + "is at most −2445896377/34359738368000. This estimate applies to the explicitly prescribed weak-field "
                        + "integral from Fedida and Kent, arXiv:2611.24227v1, equations 287–289."))),
                DescribeRole.Theorem))));
}
