using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Asymptotics;

internal sealed class StrongDecayHalfHoldBandDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Analytic/Asymptotics/StrongDecayHalfHoldBand";
    private const string Digest = "The strong-decay two-hold spectrum has an exact minimum phase radius.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Gid, Digest, "evidence-not-specified-by-formal-manifest"),
        H("Minimum phase radius for two strongly decayed returns"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("strong-decay-half-hold-band"),
                DeclarationHandle.Create(Gid + ".strong_decay_half_hold_band"),
                H("A center and two edges attain the strong-decay threshold"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let s>0, 3s²≤1 and 0≤h≤π. A finite normalized probability "
                        + "spectrum on the phase interval [−h,h] with return probabilities "
                        + "s² and s⁴ at phase multipliers one and two requires "
                        + "cos h≤(s²+2s−1)/(2(1−s)). This inequality also suffices "
                        + "for a spectrum with at most three occupied slots.")),
                    Paragraph(Text(
                        "For any supported phase θ, the cosine lies between cos h and one. "
                        + "The secant bounds its square and hence the real part of the second "
                        + "harmonic. The first and second return probabilities bound the real "
                        + "parts from above and below, respectively. At the threshold, placing "
                        + "the weights at the center and the two opposite edges gives first "
                        + "amplitude s and second amplitude −s².")),
                    Paragraph(Text(
                        "At the minimum radius, equality forces these real amplitudes and "
                        + "zero imaginary parts for every matching spectrum. The weighted "
                        + "secant slack vanishes. Every occupied phase therefore has cosine "
                        + "one or the boundary cosine."))),
                DescribeRole.Theorem))));
}
