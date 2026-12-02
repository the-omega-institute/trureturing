using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class MultiplicityFixedMeanDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/ShiftedXiPoisson/MultiplicityFixedMean";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A fixed first moment leaves a logarithmic recovery obstruction throughout the interior of its feasible interval.",
        H("Fixed first moments in Nyman multiplicity recovery"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("admissible-first-moment-interval"),
                DeclarationHandle.Create(Module + ".admissible_mean_iff"),
                H("The feasible first moments"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For integer q at least two, probability weights on the positive integers with q-th moment "
                    + "at most two attain exactly the first moments in the closed interval [1, 1 + 1/(2^q - 1)]. "
                    + "The affine line through the first two values "
                    + "of the q-th power function gives the necessary inequality. A distribution supported on "
                    + "the first two multiplicities realizes every value in the interval."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("unique-first-moment-endpoints"),
                DeclarationHandle.Create(Module + ".admissible_endpoint_unique"),
                H("Unique weights at the endpoints"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "At first moment one, the excess mean forces all mass onto multiplicity one. "
                    + "At the upper endpoint, equality in the affine bound forces support on multiplicities "
                    + "one and two. The mass and first moment determine both weights. Strictness of the secant "
                    + "inequality beyond multiplicity two uses q at least two. At q = 1 and mean two, the point mass "
                    + "at two and the equal mixture at one and three are both admissible."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("fixed-first-moment-instability"),
                DeclarationHandle.Create(Module + ".fixed_mean_coefficient_instability"),
                H("Instability for each interior first moment"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix an interior first moment. For every integer n at least two, take the parity "
                        + "witnesses from the higher-moment instability construction. Mix each with the same "
                        + "two-point distribution to hit the prescribed mean. The retained fraction of the "
                        + "witness can be chosen positive independently of n. The affine moment bound and "
                        + "the moment margin of the parity laws bound each mixture's q-th moment "
                        + "by 2 - (1 - t)/2 - τ/(2n)^q, where t = (2^q - 1)(s - 1) and τ is the "
                        + "retained fraction, equal to min(t, 1 - t)/2 and strictly between zero and one. "
                        + "The first margin is independent of n.")),
                    Paragraph(Text(
                        "The common distribution cancels in the difference of the two weights. The exact "
                        + "first-moment weighted distance is 3nτ/(2n)^q. For every k in [0, 1], "
                        + "the full-line coefficient discrepancy is at most 2πτ/((2n)^q 8^(n-1)). "
                        + "Both weights are supported on multiplicities at most 2n. The strict interior "
                        + "condition allows positive distance because the endpoints are unique. The support "
                        + "cutoff at n = 1 would limit both weights to the first two multiplicities, "
                        + "whose masses are determined by normalization and the prescribed mean. "
                        + "The lower bound concerns abstract probability weights. Applying it to actual zeros "
                        + "requires realizing the witness distributions."))),
                DescribeRole.Theorem)),
        []));
}
