using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Asymptotics.PrimeDigits;

internal sealed class DecimalPrefixRateDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixRate";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Digit/hyman2026leadingdigitsprimes");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Hyman asks for the convergence rate for the first two digits of primes in section 6.1, item 4. The strict band is uniform over every positive decimal block length and every inclusive real cutoff from ten to the nineteenth.",
        H("Hyman’s explicit convergence rate for decimal prime prefixes"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("decimal-prefix-strict-prefix-band"),
                DeclarationHandle.Create(Module + ".strict_prefix_band"),
                H("Uniform inclusive band with the all-primes denominator"),
                StatementSource.FromAuthor(Band(false)),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The frozen theorem riemannHypothesis in D5.S3.Zeros.GRH supplies the hypothesis of the Schoenfeld estimate for Chebyshev psi. The resulting estimate supplies Hyman.primeApprox at strict cell endpoints and Hyman.primeApprox_le for the inclusive denominator. With q = 10^(k - 1), K = floor(log base ten of N) and s = N/10^K, the ratio equals the prefix mass at s plus the centered moment divided by K log(10), with strict error below 15/(K log(10))^2. In the displayed formula C is the inclusive all-primes count, W is log(N), and M is the centered first moment. The symbols P and Phi denote the mass and M/log(10). That bound is strictly below 3/K^2. The numerator counts only primes with at least as many digits as the block."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("decimal-prefix-strict-two-digit-band"),
                DeclarationHandle.Create(Module + ".strict_two_digit_band"),
                H("Uniform inclusive band with the two-digit denominator"),
                StatementSource.FromAuthor(Band(true)),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every positive block length the same expansion and strict bounds hold when the denominator counts primes with at least two digits. The denominator equals the inclusive all-primes count minus four. The numerator keeps all primes matching the block, including one-digit primes when the block has length one. In the formula C is the count restricted to primes with at least two digits, and pi(N) is the inclusive all-primes count."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("decimal-prefix-coefficient-one"),
                DeclarationHandle.Create(Module + ".coefficient_one"),
                H("The signed coefficient at a decade boundary"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The mass at significand one is 1/(9q). For a two-digit block this is 1/90. The explicit coefficient is obtained by setting the clipped cell width to zero and expanding the logarithms of the rescaled cell endpoints."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("decimal-prefix-coefficient-one-ne-zero"),
                DeclarationHandle.Create(Module + ".coefficient_one_ne_zero"),
                H("The coefficient never vanishes"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A zero coefficient would give (a + 1)^(9(a + 1)) = 10^(9k + 1) a^(9a). The exponent of 2 in the left side is zero modulo nine and the exponent in the right side is one modulo nine."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("decimal-prefix-signed-decade-limit"),
                DeclarationHandle.Create(Module + ".signed_decade_limit"),
                H("Signed convergence at powers of ten"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At a power of ten the significand is exactly one. Multiplying the uniform band by the decade index makes its remainder tend to zero and gives the signed first-order limit."))),
                DescribeRole.Theorem))));

    private static Formula Band(bool twoDigits)
    {
        var n = F.Id("N");
        var a = F.Id("a");
        var k = F.Id("k");
        var q = F.Id("q");
        var decade = F.Id("K");
        var w = F.Id("W");
        var c = F.Id("C");
        var s = F.Id("s");
        var rate = new Formula.Fraction(Call("prefixCount", a, n), c);
        var mass = Call("P", a, s);
        var centered = Call("M", a, s);
        var coefficient = new Formula.Apply(F.Phi, [a, s]);
        var logScale = F.Seq(F.Open, decade, F.Sp, Call("log", F.D(1, 0)), F.Close);
        var bound = new Formula.Fraction(F.D(1, 5), new Formula.Power(logScale, F.D(2)));
        var domain = F.Seq(
            F.Forall, F.Sp, k, F.Sp, F.InMacro, F.Sp, F.Mathbb, F.Grp(F.Id("N")), F.Comma, F.Sp,
            a, F.Sp, F.InMacro, F.Sp, F.Mathbb, F.Grp(F.Id("N")), F.Comma, F.Sp,
            n, F.Sp, F.InMacro, F.Sp, F.Mathbb, F.Grp(F.Id("R")), F.Comma, F.Sp,
            F.Seq(F.D(1), F.Leq, F.Sp, k), F.Sp, F.Land, F.Sp,
            q, F.Leq, F.Sp, a, F.Lt, F.Sp, new Formula.Power(F.D(1, 0), k), F.Sp, F.Land, F.Sp,
            new Formula.Power(F.D(1, 0), F.D(1, 9)), F.Leq, F.Sp, n, F.Sp, F.Longrightarrow, F.Sp);
        var bounds = F.Seq(
            F.D(1), F.Leq, F.Sp, new Formula.Fraction(w, n), c, F.Sp, F.Land, F.Sp,
            F.D(0), F.Lt, F.Sp, c, F.Sp, F.Land, F.RowBreak, F.Grp(),
            new Formula.Absolute(F.Seq(rate, F.Minus, mass, F.Minus, new Formula.Fraction(centered, w))),
            F.Lt, F.Sp, new Formula.Fraction(F.D(1, 2), new Formula.Power(w, F.D(2))), F.Sp, F.Land, F.Sp,
            new Formula.Absolute(F.Seq(rate, F.Minus, mass, F.Minus, new Formula.Fraction(coefficient, decade))),
            F.Lt, F.Sp, bound, F.Lt, F.Sp, new Formula.Fraction(F.D(3), new Formula.Power(decade, F.D(2))));
        var denominator = F.Seq(c, F.Eq, F.Sp, Call("primeCount", n), F.Minus, F.D(4), F.Sp, F.Land, F.Sp);
        return F.Disp(F.Seq(domain, twoDigits ? denominator : F.Grp(), bounds));
    }
}
