using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic;

internal sealed class RecordLinkedTidalTraceDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Analytic/RecordLinkedTidalTrace";
    private const string Digest = "Record-linked angular calibration gives a sharp centered covariance trace.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Gid, Digest, "evidence-not-specified-by-formal-manifest"),
        H("Sharp trace under record-linked angular calibration"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("sharp-record-linked-tidal-trace"),
                DeclarationHandle.Create(Gid + ".sharp_record_linked_tidal_trace"),
                H("Balanced signs distinguish stationary and record-linked gains"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "A finite probability law carries two real input coordinates. At each "
                        + "record the two gain columns have unit norm and absolute inner product "
                        + "at most c. The centered output energy is the trace "
                        + "of the output covariance. The calibration law forces "
                        + "0≤c≤1 through the prescribed column witness. The deficit "
                        + "on a single orthogonally read record fixes the amplification "
                        + "coefficient uniquely at 1+c.")),
                    Paragraph(Text(
                        "The gap below (1+c) times the input second moment is the sum of the "
                        + "squared output mean and the averaged local mixing gap. Both terms "
                        + "are nonnegative. Equality requires a zero output mean and saturation "
                        + "of the signed overlap contribution on each positive-weight record. "
                        + "For positive correlation allowance it also requires equal input "
                        + "magnitudes on those records. These conditions suffice for equality.")),
                    Paragraph(Text(
                        "Split each input amplitude into four equally weighted sign records. "
                        + "Couple the gain-column inner product to the product of the signs. "
                        + "Opposite records then have identical gain and cancel in the output "
                        + "mean. This construction attains the amplified trace. Every fixed "
                        + "unit-column gain on the same balanced inputs retains the original "
                        + "second moment. Unit columns are needed to fix the response scale."))),
                DescribeRole.Theorem))));
}
