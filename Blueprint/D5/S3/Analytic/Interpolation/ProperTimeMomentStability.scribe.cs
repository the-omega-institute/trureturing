using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Interpolation;

internal sealed class ProperTimeMomentStabilityDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Analytic/Interpolation/ProperTimeMomentStability";
    private const string Digest =
        "A negative sector-time moment controls recovery through the singular proper-time map.";
    private static readonly LibraryNoteRef Williamson =
        LibraryNoteRef.Create("D5/L/Convexity/mcneilneslehova2009williamson");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Gid, Digest, "noncomputational-analytic-estimate"),
        H("Proper-time recovery under a negative moment bound"),
        Blocks(
            Describe.Lean(DescribeId.Create("proper-time-ordinate"),
                DeclarationHandle.Create(Gid + ".properTime"), H("Proper-time ordinate"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For w > a > 0 and β ≥ 0 the ordinate is β divided by √(w²−a²)."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("proper-time-tail-density"),
                DeclarationHandle.Create(Gid + ".properTimeTailDistanceDensity"),
                H("Weighted difference of sector-time tails"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "At offset x from a, multiply the absolute strict-tail difference by "
                    + "the absolute derivative of the ordinate at a+x."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("negative-moment-proper-time-rate"),
                DeclarationHandle.Create(Gid + ".proper_time_tail_distance_le"),
                H("The recovery rate under a negative moment bound"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Williamson),
                Blocks(Paragraph(Text(
                    "Take 0 < a < b, β ≥ 0, 1/2 < p < 2, and two probability laws on [a,b] "
                    + "with no mass at a. For each law, (w−a)^(−p) is integrable and "
                    + "its integral is at most M ≥ 0. There is a nonnegative C depending "
                    + "only on a, b, β, p, and M. For every ε ≥ 0 and both laws with "
                    + "survival error at most ε on [a,b], the weighted tail difference "
                    + "is integrable on (0,b−a]. Its integral there is at most "
                    + "C ε^((p−1/2)/(p+1)).")),
                    Paragraph(Text(
                        "The local minimum-kernel identity controls the inverse-weighted "
                        + "tail energy on each interval from its two boundary terms and "
                        + "the signed measure on the interval open at the left. The moment "
                        + "bound controls their mass near a. Away from a, summing the "
                        + "Cauchy–Schwarz bounds over dyadic intervals gives a geometric series. "
                        + "Use ε^(1/(p+1)) as the cutoff, and integrate the negative moment "
                        + "majorant on the interval below it."))),
                DescribeRole.Theorem))));
}
