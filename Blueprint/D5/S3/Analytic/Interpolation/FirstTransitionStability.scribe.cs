using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Interpolation;

internal sealed class FirstTransitionStabilityDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Analytic/Interpolation/FirstTransitionStability";
    private const string Digest =
        "Uniform error in a first-transition survival curve controls the area between the sector-time tails.";
    private static readonly LibraryNoteRef Williamson =
        LibraryNoteRef.Create("D5/L/Convexity/mcneilneslehova2009williamson");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Gid, Digest, "noncomputational-analytic-estimate"),
        H("Stability of the sector-time law from first-transition survival"),
        Blocks(
            Describe.Lean(DescribeId.Create("sector-time-tail"),
                DeclarationHandle.Create(Gid + ".tail"), H("Strict upper tail"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The tail at t integrates the indicator of w > t against a sector-time law."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("first-transition-survival"),
                DeclarationHandle.Create(Gid + ".survival"), H("Survival at a uniform phase"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Williamson),
                Blocks(Paragraph(Text(
                    "The survival at time t is the sector-law average of max(1 − t/w, 0)."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("sector-time-tail-area"),
                DeclarationHandle.Create(Gid + ".tail_area_le"),
                H("An error bound for the area between the two tails"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Williamson),
                Blocks(Paragraph(Text(
                    "For 0 < a ≤ b, take two probability laws on the closed interval [a,b]. "
                    + "If their survival curves differ by at most ε ≥ 0 there, the integral over "
                    + "[a,b] of the absolute difference of their strict upper tails is at most "
                    + "(b−a)ε + b√(2(b−a)ε/a).")),
                    Paragraph(Text(
                        "Reweight the two laws by the inverse sector time. Integrate the product "
                        + "of two upper-tail indicators to obtain the minimum of their thresholds. "
                        + "The weighted laws have equal first moments, so the minimum-kernel identity "
                        + "bounds the integrated square of their tail difference by 2ε/a. "
                        + "The ordinary tail equals survival plus t times the weighted tail. "
                        + "Cauchy–Schwarz on [a,b] gives the stated area bound."))),
                DescribeRole.Theorem),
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
                    + "with no mass at a. Each law has an integrable negative moment "
                    + "of order p at a, bounded by M ≥ 0. If their survival curves on [a,b] "
                    + "differ by at most 0 < ε ≤ 1, the weighted tail integral is at most "
                    + "C ε^((p−1/2)/(p+1)), where C depends only on a, b, β, p, and M.")),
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
