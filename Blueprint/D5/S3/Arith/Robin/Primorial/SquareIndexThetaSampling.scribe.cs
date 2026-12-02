using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Robin.Primorial;

internal sealed class SquareIndexThetaSamplingDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/Robin/Primorial/SquareIndexThetaSampling.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A one-sided Chebyshev theta bound along the primes of square index controls the corresponding global sign of the Chebyshev psi error.",
        H("Chebyshev estimates from square-index primes"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("square-index-prime"),
                DeclarationHandle.Create(Prefix + "squareIndexPrime"),
                H("Prime at a square index"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For positive j, squareIndexPrime(j) is the prime of rank j², counting the first prime at rank one."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("square-index-count"),
                DeclarationHandle.Create(Prefix + "primeCounting_squareIndexPrime"),
                H("Prime count at a sampled prime"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For positive j, the prime counting function at the prime of rank j² equals j²."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("preceding-square"),
                DeclarationHandle.Create(Prefix + "theta_signed_error_le_preceding_squareIndex"),
                H("Positive error at the preceding sampled prime"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Moving a natural cutoff backwards to the preceding square-index prime preserves the positive signed error up to the sum of the omitted prime logarithms. There are at most twice the square root of the prime count such logarithms."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("following-square"),
                DeclarationHandle.Create(Prefix + "theta_signed_error_le_following_squareIndex"),
                H("Negative error at the following sampled prime"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a negative signed error move forward to the next sample. Once the count at twice the cutoff has reached that rank, the loss is at most the rank gap times log of twice the cutoff."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("reach-next-square"),
                DeclarationHandle.Create(Prefix + "eventually_following_squareIndex_reached"),
                H("The following sample is reached within a factor of two"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The unconditional theta asymptotic gives a dyadic increment large enough to contain the next square rank for all sufficiently large cutoffs."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("sampled-theta-bound"),
                DeclarationHandle.Create(Prefix + "SampledThetaBound"),
                H("One-sided sampled theta bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a fixed sign, the corresponding signed theta error is eventually bounded by a nonnegative constant times the square root of the sampled prime times the square of its logarithm."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("prime-samples-diverge"),
                DeclarationHandle.Create(Prefix + "squareIndexPrime_tendsto"),
                H("The sampled primes tend to infinity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The nth-prime lower bound and the growth of the square ranks give the limit."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("theta-scale"),
                DeclarationHandle.Create(Prefix + "thetaScale"),
                H("Square-root logarithmic scale"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The comparison scale at x is sqrt(x) times log(x) squared."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("natural-cutoff-bound"),
                DeclarationHandle.Create(Prefix + "sampledThetaBound_natural"),
                H("Transfer to natural cutoffs"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For either fixed sign, the preceding and following sample estimates extend the sampled bound to all sufficiently large natural cutoffs with the same order of growth."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("real-psi-bound"),
                DeclarationHandle.Create(Prefix + "sampledThetaBound_realPsi"),
                H("Transfer to real Chebyshev psi cutoffs"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Flooring the cutoff and estimating the contribution of higher prime powers extends the one-sided natural theta bound to the corresponding real psi bound."))),
                DescribeRole.Theorem))));
}
