using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Asymptotics.PrimeDigits;

internal sealed class DecimalPrefixCountsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixCounts";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Decimal blocks are represented by their width and their integer value. The half-open cells describe the digit condition and give the exact endpoint correction for inclusive counts.",
        H("Inclusive prime counts for decimal prefixes"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("decimal-prefix-hasprefix-iff"),
                DeclarationHandle.Create(Module + ".hasPrefix_iff"),
                H("Prefix membership and the minimum length"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A decimal block of length k defines intervals with left end a times a power of ten and right end (a + 1) times that same power. The interval condition must be accompanied by the requirement that the integer have at least k digits."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("decimal-prefix-endpoint-error"),
                DeclarationHandle.Create(Module + ".endpoint_error"),
                H("The inclusive endpoint correction"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each strict cell uses a difference of strict prime counts. The inclusive numerator adds the cutoff atom and subtracts the short primes. A short prime in a cell divides the block value after removal of its trailing zeros. There is at most one such prime, so the two corrections differ by at most one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("decimal-prefix-two-digit-denominator"),
                DeclarationHandle.Create(Module + ".two_digit_denominator"),
                H("The denominator for primes of length at least two"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every real cutoff at least seven, the only primes excluded from the all-primes denominator are 2, 3, 5 and 7."))),
                DescribeRole.Theorem))));
}
