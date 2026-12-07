using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Asymptotics.PrimeDigits;

internal sealed class DecimalPrefixMomentsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixMoments";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two integrals of the decimal prefix indicator give the cutoff-dependent leading mass and its centered logarithmic correction.",
        H("Logarithmic moments of decimal prefix cells"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("decimal-prefix-moments"),
                DeclarationHandle.Create(Module + ".moments"),
                H("Mass and centered first moment"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Put q = 10^(k - 1), alpha = a/q, beta = (a + 1)/q, delta = 1/q, u = max(alpha, min(beta, s)), and B = beta log(beta) - alpha log(alpha). The mass is (delta/9 + u - alpha)/s. The centered first moment is ((delta/9)(log(s) + (10/9) log(10)) - B/9 + u log(s/u) - alpha log(s/alpha))/s. The earlier cells use the geometric sums 1/9 and 10/81. The final cell is clipped at the cutoff."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("decimal-prefix-primecount-approx"),
                DeclarationHandle.Create(Module + ".primeCount_approx"),
                H("The prime approximation on a union of cells"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The effective strict prime-count estimate is applied to both ends of each complete or clipped cell. The sum of square roots of the complete-cell endpoints is controlled by a geometric series. The inclusive endpoint correction contributes at most one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("decimal-prefix-integral-eq-sum"),
                DeclarationHandle.Create(Module + ".integral_eq_sum"),
                H("The logarithmic integral on the clipped cells"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The logarithmic integral is truncated below 2. Its differences across complete and clipped cells add up to the integral of the prefix indicator divided by log(t) from 2 to the cutoff."))),
                DescribeRole.Theorem))));
}
