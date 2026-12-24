using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Primes;

internal sealed class HarmonicPrefixCancellationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/Primes/HarmonicPrefixCancellation.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A base-p prefix detects prime-power cancellation in harmonic fractions.",
        H("Local harmonic cancellation"),
        Blocks(
            Paragraph(Text("Research 16 asks about simultaneous cancellation. The test here handles one prime at a time.")),
            Describe.Lean(
                DescribeId.Create("harmonic-prefixval"),
                DeclarationHandle.Create(Prefix + "prefixVal"),
                H("Prefix valuation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a prime p and positive b, the denominator valuation is below b exactly when p divides the numerator at the index divided by the bth power of p, rounded down. Separating the indices divisible by that power leaves an error of p-adic norm less than one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("harmonic-harmonic-den-dvd-lcmupto"),
                DeclarationHandle.Create(Prefix + "harmonic_den_dvd_lcmUpto"),
                H("A common denominator"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Induct on the index. Each new reciprocal has denominator dividing the new least common multiple, as does the old sum."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("harmonic-commonfactor"),
                DeclarationHandle.Create(Prefix + "commonFactor"),
                H("Clearing multiplier"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Divide the least common multiple by the reduced harmonic denominator."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("harmonic-g"),
                DeclarationHandle.Create(Prefix + "G"),
                H("Harmonic common divisor"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Take the gcd of the absolute cleared numerator and the least common multiple."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("harmonic-commonfactor-mul-den"),
                DeclarationHandle.Create(Prefix + "commonFactor_mul_den"),
                H("Exact division"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Multiplication by the denominator restores the least common multiple because the division is exact."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("harmonic-cleared-value"),
                DeclarationHandle.Create(Prefix + "cleared_value"),
                H("Clearing the fraction"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The multiplier times the signed reduced numerator equals the least common multiple times the harmonic number."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("harmonic-g-eq-commonfactor"),
                DeclarationHandle.Create(Prefix + "G_eq_commonFactor"),
                H("Cancellation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Coprimality of the reduced numerator and denominator leaves exactly the clearing multiplier in the gcd."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("harmonic-g-mul-den"),
                DeclarationHandle.Create(Prefix + "G_mul_den"),
                H("Product identity"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The common divisor times the reduced denominator equals the least common multiple."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("harmonic-g-ne-zero"),
                DeclarationHandle.Create(Prefix + "G_ne_zero"),
                H("Nonvanishing"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The common divisor cannot vanish since the least common multiple is nonzero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("harmonic-g-factorization"),
                DeclarationHandle.Create(Prefix + "G_factorization"),
                H("Splitting the prime exponent"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The exponents in the common divisor and the reduced denominator sum to the integer logarithm of the index to base p."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("harmonic-g-local-criterion"),
                DeclarationHandle.Create(Prefix + "G_local_criterion"),
                H("The local test"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For positive r the rth power of p divides the common divisor exactly when r is at most the integer logarithm a and the harmonic numerator at the index divided by p to the power a minus r plus one, rounded down, is divisible by p. Apply the prefix valuation test to the exponent split."))),
                DescribeRole.Theorem)),
        []));
}
