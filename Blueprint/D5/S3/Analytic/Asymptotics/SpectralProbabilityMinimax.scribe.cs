using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Asymptotics;

internal sealed class SpectralProbabilityMinimaxDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Analytic/Asymptotics/SpectralProbabilityMinimax";
    private const string Digest = "Finite survival-probability losses admit a sharp half-angle-window minimax certificate.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Gid, Digest, "evidence-not-specified-by-formal-manifest"),
        H("Finite survival-probability minimax certificate"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("spectral-probability-minimax"),
                DeclarationHandle.Create(Gid + ".spectral_probability_minimax"),
                H("Autocorrelation, sharp probability cap and alternating errors"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "On a finite index type let w(i) be nonnegative weights summing to one "
                        + "and v(i) real frequencies with |v(i)| ≤ 1. Write "
                        + "L(x) = 1−[(∑ᵢ w(i)cos(xv(i)))² + (∑ᵢ w(i)sin(xv(i)))²] "
                        + "and D(x) = 1−cos(2x). For every real x, "
                        + "L(x) = ∑ᵢ∑ⱼ w(i)w(j)(1−cos(x(v(i)−v(j)))). "
                        + "For 0 ≤ x ≤ π/2, one has 0 ≤ L(x) ≤ D(x)/2 = sin²(x). "
                        + "For 0 < s ≤ t ≤ π/2, one has L(s)D(t) ≤ L(t)D(s). "
                        + "For each k in [0,1/2], a normalized nonnegative two-frequency "
                        + "distribution in the same band realizes the probability loss kD(x) "
                        + "for all real x.")),
                    Paragraph(Text(
                        "Let A be a real-valued target function. If 0 < s ≤ t ≤ π/2, "
                        + "0 ≤ k ≤ 1/2, e ≥ 0, A(s)−kD(s)=e and A(t)−kD(t)=−e, "
                        + "then max(|L(s)−A(s)|, |L(t)−A(t)|) ≥ e. "
                        + "The candidate kD has maximum absolute error exactly e at those times.")),
                    Paragraph(Text(
                        "Expand the amplitude modulus squared by multiplying the two finite sums. "
                        + "The cosine subtraction identity gives the autocorrelation formula. "
                        + "The pair weights w(i)w(j) sum to one, and the frequencies "
                        + "(v(i)−v(j))/2 lie in [−1,1]. "
                        + "Applying the ordered cosine-loss ratio theorem at 2s and 2t "
                        + "gives the ratio inequality and the alternating-error certificate. "
                        + "For the sharper cap, the real part of the amplitude is at least "
                        + "cos(x) ≥ 0 on [0,π/2]. Its square is therefore at least cos²(x), "
                        + "so the probability loss is at most 1−cos²(x)=sin²(x).")),
                    Paragraph(Text(
                        "Choose the two edge frequencies −1 and 1 with weights "
                        + "q=(1−√(1−2k))/2 and 1−q. Their probability loss equals "
                        + "2q(1−q)D(x)=kD(x). If an alternating-error candidate also has "
                        + "absolute error at most e throughout a window contained in [0,π/2] "
                        + "and containing s and t, this distribution achieves the exact "
                        + "minimax error e over that window. If A(t)−D(t)/2=e≥0, "
                        + "the cap gives a lower bound e at t and the equal-weight "
                        + "edge distribution attains it there."))),
                DescribeRole.Theorem))));
}
