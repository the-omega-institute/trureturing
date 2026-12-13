using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Primes;

internal sealed class PrimeReciprocalRecoveryDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/Primes/PrimeReciprocalRecovery.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A sum of reciprocals of distinct primes determines the primes.",
        H("Recovering primes from a reciprocal sum"),
        Blocks(
            Paragraph(Text(
                "In the two-prime extension count of Research 16, each exceptional prime contributes "
                + "its reciprocal to the leading coefficient. This arithmetic argument recovers a "
                + "finite exceptional set from that coefficient independently of the counting estimate.")),
            Describe.Lean(
                DescribeId.Create("prime-reciprocal-denominator"),
                DeclarationHandle.Create(Prefix + "reciprocal_sum_den"),
                H("The reduced denominator"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For any finite set of primes the reduced denominator of the sum of their "
                    + "reciprocals is their product. The empty sum has denominator one. At each "
                    + "insertion the new prime is coprime to the old product. The denominator of "
                    + "the sum divides the product of the two denominators. Subtracting each "
                    + "summand in turn and using coprimality shows that both denominators divide "
                    + "the new denominator, proving equality."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("prime-reciprocal-injectivity"),
                DeclarationHandle.Create(Prefix + "reciprocal_sum_injective"),
                H("Unique recovery"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Two finite sets of primes with equal reciprocal sums coincide. Equality "
                    + "of denominators gives equality of the products. Taking the set of prime "
                    + "factors of each product recovers the two original sets."))),
                DescribeRole.Theorem)),
        []));
}
