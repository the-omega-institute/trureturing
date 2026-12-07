using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Divisors;

internal sealed class RadicalQuotientMinimumDocument : IScribeDocumentDefinition
{
    private const string Result = "D5/S3/Arith/Divisors/RadicalQuotientMinimum."
        + "normalized_divisor_sum_minimum_at_primorial";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Factorization/karttunen2026a401714");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The primorial support uniquely minimizes the normalized sum of unitary and squarefree divisors.",
        H("The divisor-sum minimum at fixed radical quotient"),
        Blocks(
            Paragraph(Text(
                "For a positive integer n, write rad(n) for the product of its distinct prime "
                + "divisors. Let U(n) sum the divisors d with gcd(d,n/d)=1, and let S(n) "
                + "sum the squarefree divisors. Set J(n)=(U(n)+S(n))/n.")),
            Describe.Lean(
                DescribeId.Create("radical-quotient-minimum-at-primorial"),
                DeclarationHandle.Create(Result),
                H("Attainment and uniqueness"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text(
                        "Fix a positive integer m. Let a be m times the product of all "
                        + "primes at most m, with the empty product equal to one. Every prime "
                        + "dividing m is at most m, so a has exactly this prime support and "
                        + "a/rad(a)=m. For every positive n with n/rad(n)=m and with every prime "
                        + "at most m dividing n, J(a) is at most J(n), with equality exactly "
                        + "when n=a.")),
                    Paragraph(Text(
                        "At a fixed quotient, each prime in the support has exponent one more "
                        + "than its exponent in m. For nested supports the exponents therefore "
                        + "agree on the smaller support, and each extra prime p has exponent one. "
                        + "The exact divisor-product formulas multiply both numerator sums by "
                        + "p+1 per extra prime while the integer in the denominator picks up p. "
                        + "Each resulting multiplier 1+1/p is strictly greater than one and "
                        + "J(a) is positive. Equality forces equal support, which reconstructs "
                        + "the same integer from the quotient and the radical."))),
                DescribeRole.Theorem))));
}
