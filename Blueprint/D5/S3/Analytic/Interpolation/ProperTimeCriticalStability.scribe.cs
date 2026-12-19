using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Interpolation;

internal sealed class ProperTimeCriticalStabilityDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Analytic/Interpolation/ProperTimeCriticalStability";
    private const string Digest =
        "An inverse second moment yields logarithmic stability for the proper-time law.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Gid, Digest, "noncomputational-analytic-estimate"),
        H("Proper-time stability at the inverse second moment"),
        Blocks(
            Describe.Lean(DescribeId.Create("critical-proper-time-rate"),
                DeclarationHandle.Create(Gid + ".proper_time_critical_tail_distance_le"),
                H("The critical recovery rate"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Take 0 < a < b, β ≥ 0 and M ≥ 0. There is a nonnegative C "
                        + "depending only on a, b, β and M. For each error 0 < ε ≤ 1 "
                        + "and each pair of probability laws on [a,b] with no atom at a, "
                        + "assume their survival error on [a,b] is at most ε and that "
                        + "the inverse second moment of w−a is integrable and at most M "
                        + "for each law. The proper-time weighted tail difference is "
                        + "integrable on (0,b−a], with integral at most "
                        + "C √ε (1 + √log(1/ε)).")),
                    Paragraph(Text(
                        "Apply the local tail energy identity to the inverse-weighted laws. "
                        + "Keep the right endpoint term and weight the cumulative energy by "
                        + "the negative derivative of the reciprocal squared distance from a. "
                        + "Fubini bounds the resulting cumulative "
                        + "mass terms by the full inverse second moments. Weighted "
                        + "Cauchy–Schwarz gives the square root of the logarithm. The cutoff "
                        + "(b−a)ε^(1/3) also gives a √ε bound on the part next to a."))),
                DescribeRole.Theorem))));
}
