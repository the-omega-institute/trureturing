using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.ZetaTail;

internal sealed class DyadicLogMomentDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Weil/ZetaTail/DyadicLogMoment";
    private const string Digest =
        "Dyadic band growth determines the logarithmic tail and its divergence threshold.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Gid, Digest, "analytic-inequality"),
        H("Logarithmic moments from dyadic band counts"),
        Blocks(
            Describe.Lean(DescribeId.Create("dyadic-log-moment-tail"),
                DeclarationHandle.Create(Gid + ".logMomentTail_of_dyadic_count"),
                H("Finite tail bounds above exponent two and divergence at or below two"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let ν be a measure on the real line, G ≥ 2, s ≥ 0 and c > 0. For each natural "
                        + "number j set x = G 2ʲ and assume the mass of (x,2x] is between c x log x "
                        + "and C x log x. The tail T is the extended nonnegative integral of "
                        + "1/[t(log t)^s] against ν on (G,∞).")),
                    Paragraph(Text(
                        "For s > 2 put I = (log G)^(2−s)/[(s−2)log 2]. Then T lies between "
                        + "2^(−s−1)c I and C[(log G)^(1−s)+I]. For s ≤ 2 the tail equals infinity. "
                        + "The cutoff atom at G is outside the integral, and every subsequent band "
                        + "includes only its right endpoint.")),
                    Paragraph(Text(
                        "The bands partition the strict tail. On each band the kernel and mass bounds "
                        + "give lower and upper multiples of (log G + j log 2)^(1−s). "
                        + "Above the threshold the decreasing series is bracketed by the integral "
                        + "and the integral plus the first term. At the threshold and below, a suffix "
                        + "of the lower series dominates a positive multiple of the harmonic series.")),
                    Paragraph(Text(
                        "The theorem applies to any measure satisfying the specified band bounds. "
                        + "For zero ordinates the application requires a separate identification of the "
                        + "counting measure with the multiplicity-weighted spectrum and a separate "
                        + "transport argument for the readout law. The frozen theorem riemannHypothesis from "
                        + "D5.S3.Zeros.GRH gives Re(ρ) = 1/2 for each counted strip zero ρ. "
                        + "The strip conditions exclude both trivial zeros and 1."))),
                DescribeRole.Theorem))));
}
