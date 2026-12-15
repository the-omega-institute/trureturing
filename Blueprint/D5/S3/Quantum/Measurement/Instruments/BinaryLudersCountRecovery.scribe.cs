using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.Instruments;

internal sealed class BinaryLudersCountRecoveryDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Measurement/Instruments/BinaryLudersCountRecovery.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For Quantum Geometry §2.1, fix the distinct, ordered eigenvalues of one binary effect in [0, 1].",
        H("Population recovery from repeated binary Lüders measurements"),
        Blocks(
            Paragraph(Text(
                "Apply the two Lüders branches of the same effect at every step, with no intervening dynamics. "
                + "For any string with k successes in N steps, the effects commute and the string effect "
                + "is E^k (1 − E)^(N − k). The spectral theorem gives the probability by weighting each "
                + "eigenvalue's contribution by the population of its eigenspace. There are N choose k "
                + "such strings, giving the entries of the count-law matrix used below. Each population "
                + "is physically realized by mixing one unit-vector state from each eigenspace. "
                + "[Haapasalo, Heinosaari and Kuramochi, §6.2, Eq. (25) and proof of Theorem 2]"
                + "(https://arxiv.org/pdf/1603.04271#page=10)")),
            Paragraph(Text(
                "Conditional on the spectral value, the string law is the classical repeated Bernoulli law. "
                + "The inverse gain concerns deterministic recovery from the exact mixture of count laws "
                + "and propagates errors in those laws. It applies to spectral populations. "
                + "Sharp measurement by stochastic postprocessing has a separate criterion. "
                + "[Haapasalo, Heinosaari and Kuramochi, Theorem 3]"
                + "(https://arxiv.org/pdf/1603.04271#page=11)")),
            Describe.Lean(
                DescribeId.Create("binary-luders-informative-length"),
                DeclarationHandle.Create(Module + "informative_length"),
                H("First informative count length"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "With r spectral values, the first informative length is r − 1. For a scalar effect "
                        + "the spectral population is fixed, so zero steps suffice. Binomial expansion "
                        + "expresses every needed power moment as a linear functional of the counts. "
                        + "Distinct nodes then give injectivity by the finite moment theorem.")),
                    Paragraph(Text(
                        "At a shorter length, choose the barycentric weight at a node as the reciprocal "
                        + "of the product of the differences from all other nodes. The leading-coefficient "
                        + "identity for Lagrange interpolation puts these weights in the kernel of the count "
                        + "matrix. Each column has total mass one, so the weights sum to zero. Normalizing "
                        + "their positive and negative parts gives two populations with identical count "
                        + "laws and total variation one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("binary-luders-inverse-modulus"),
                DeclarationHandle.Create(Module + "inverse_gain_and_modulus"),
                H("Sharp inverse gain and attained modulus"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "At the first informative length with at least two spectral values, the count "
                        + "matrix is square and invertible. The least amplification A is the maximum "
                        + "total variation between two columns of its inverse. The signed gain theorem "
                        + "gives the bound for mass-zero perturbations. The inverse preserves total "
                        + "mass, so normalizing the positive and negative parts of a maximizing column "
                        + "difference produces populations with distance one and count-law distance 1/A.")),
                    Paragraph(Text(
                        "At a nonnegative count-law error budget s, interpolate between the attaining "
                        + "populations with weight min(1, A s). This realizes the exact capped modulus. "
                        + "[Ipsen and Selee, §3](https://doi.org/10.1137/090752948)"))),
                DescribeRole.Theorem))));
}
