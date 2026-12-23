using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Asymptotics.PrimeDigits;

internal sealed class DecimalPrefixCutoffsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixCutoffs";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The ratio tracks a continuous function of the cutoff significand. Every point in the range is approached along integer cutoffs.",
        H("Cluster intervals and decade equivalents for decimal prime prefixes"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("decimal-prefix-image-mass-icc"),
                DeclarationHandle.Create(Module + ".image_mass_Icc"),
                H("Exact image of the mass function"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The mass decreases on the first and last pieces, increases on the middle piece, and has the same value at 1 and 10. Its extreme values occur at the normalized block endpoints. Continuity fills the closed interval between them."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("decimal-prefix-primeratio-cluster-sets"),
                DeclarationHandle.Create(Module + ".primeRatio_cluster_sets"),
                H("Exact cluster sets for the all-primes ratio"),
                StatementSource.FromAuthor(ClusterSets(false)),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The band and the bounded centered moment imply that the ratio approaches the cutoff-dependent mass. For a fixed significand s below ten, round s times 10^j down. For ten use 10^(j + 1) - 1. These integer sequences realize every value in the interval from 1/(9a) through 10/(9(a + 1)) for both real and integer cutoffs."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("decimal-prefix-twodigitprimeratio-cluster-sets"),
                DeclarationHandle.Create(Module + ".twoDigitPrimeRatio_cluster_sets"),
                H("Exact cluster sets with the two-digit denominator"),
                StatementSource.FromAuthor(ClusterSets(true)),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For each block of positive length the interval is the same with the denominator restricted to primes of length at least two. Its endpoints are distinct. For prefix 10 the limits along 10^j and 11 times 10^j are 1/90 and 10/99. For prefix 99 the endpoints are 1/891 and 1/90."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("decimal-prefix-primeratio-absolute-decade-equivalent"),
                DeclarationHandle.Create(Module + ".primeRatio_absolute_decade_equivalent"),
                H("Absolute error at powers of ten"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For each two-digit block a from 10 to 99, the all-primes ratio at the inclusive cutoff 10^j has absolute deviation from 1/90 asymptotic to |c_a|/j, with the explicit nonzero coefficient given by the rate module. This answers the decimal prime-prefix rate question in Hyman v1, section 6.1, item 4. The displayed declaration supplies the same absolute equivalent from 1/(9q) for every positive width."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("hyman-2026-decimal-prime-prefix-rate"), ResolutionKind.Proved,
                    [
                        DeclarationHandle.Create("D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixRate.coefficient_one"),
                        DeclarationHandle.Create("D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixRate.coefficient_one_ne_zero"),
                    ])),
            Describe.Lean(
                DescribeId.Create("decimal-prefix-twodigitprimeratio-absolute-decade-equivalent"),
                DeclarationHandle.Create(Module + ".twoDigitPrimeRatio_absolute_decade_equivalent"),
                H("Exact inverse-decade rate among primes of length at least two"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The signed limit has baseline 1/(9q) with either denominator. The length-two hypothesis sets q = 10, so the absolute deviation from 1/90 is asymptotic to |c|/j at 10^j. For a one-digit block the limit is 1/9."))),
                DescribeRole.Theorem))));

    private static Formula ClusterSets(bool twoDigits)
    {
        var a = F.Id("a");
        var k = F.Id("k");
        var ratio = F.Id(twoDigits ? "twoDigitPrimeRatio" : "primeRatio");
        var end = F.Seq(F.D(9), F.Open, a, F.Plus, F.D(1), F.Close);
        var interval = F.Seq(F.OpenBracket,
            new Formula.Fraction(F.D(1), F.Seq(F.D(9), a)), F.Comma, F.Sp,
            new Formula.Fraction(F.D(1, 0), end), F.CloseBracket);
        return F.Disp(F.Seq(
            F.Forall, F.Sp, a, F.Comma, F.Sp, k, F.Sp, F.InMacro, F.Sp, F.Mathbb, F.Grp(F.Id("N")), F.Comma, F.Sp,
            F.Seq(F.D(1), F.Leq, F.Sp, k), F.Sp, F.Land, F.Sp,
            new Formula.Power(F.D(1, 0), F.Seq(k, F.Minus, F.D(1))),
            F.Leq, F.Sp, a, F.Lt, F.Sp, new Formula.Power(F.D(1, 0), k), F.Sp, F.Longrightarrow, F.Sp,
            Call("realClusters", ratio, a), F.Eq, F.Sp, Call("integerClusters", ratio, a), F.Eq, F.Sp, interval));
    }
}
