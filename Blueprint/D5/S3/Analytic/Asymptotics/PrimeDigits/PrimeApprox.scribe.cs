using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Asymptotics.PrimeDigits;

internal sealed class PrimeApproxDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/Asymptotics/PrimeDigits/PrimeApprox";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "primesLT(x) counts primes strictly less than the real number x. li(x) is the integral of 1/log(t) from 2 to x for x at least 2, and is zero below 2.",
        H("Explicit prime counting"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("prime-digits-primeapprox-psiestimate"),
                DeclarationHandle.Create(Module + ".PsiEstimate"),
                H("Pointwise Chebyshev psi estimate"),
                StatementSource.FromAuthor(Disp(
                    Seq(Seq(Operatorname, Grp(F.Id("PsiEstimate"))), Sp, Eq, Sp, Seq(Seq(Seq(Forall, Sp, F.Id("x"),
                    Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("R")))), Comma, Sp), Seq(Seq(D(5, 0, 0, 0), Sp, Leq, Sp,
                    F.Id("x")), Sp, Longrightarrow, Sp, Seq(new Formula.Absolute(Seq(new
                    Formula.Apply(Seq(Operatorname, Grp(Seq(F.Id("Chebyshev"), Dot, F.Id("psi")))), [F.Id("x")]),
                    Sp, Minus, Sp, F.Id("x"))), Sp, Leq, Sp, Seq(Seq(new Formula.Fraction(D(7), D(8)), Sp, Cdot, Sp,
                    Seq(Sqrt, Grp(F.Id("x")))), Sp, Cdot, Sp, new Formula.Power(new Formula.Apply(Log, [F.Id("x")]),
                    D(2))))))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The predicate is a bound on Chebyshev.psi at every real x at least 5000."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("prime-digits-primeapprox-li"),
                DeclarationHandle.Create(Module + ".li"),
                H("Logarithmic integral starting at two"),
                StatementSource.FromAuthor(Disp(
                    Seq(Seq(Seq(Forall, Sp, F.Id("x"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("R")))), Comma, Sp),
                    Seq(new Formula.Apply(Seq(Operatorname, Grp(F.Id("li"))), [F.Id("x")]), Sp, Eq, Sp, new
                    Formula.Apply(Seq(Operatorname, Grp(F.Id("ite"))), [Seq(D(2), Sp, Leq, Sp, F.Id("x")), Seq(Int,
                    Underscore, Grp(D(2)), Caret, Grp(F.Id("x")), Sp, new Formula.Fraction(D(1), new
                    Formula.Apply(Log, [F.Id("t")])), Sp, F.Id("d"), F.Id("t")), D(0)]))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The value is zero below two."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("prime-digits-primeapprox-primeslt"),
                DeclarationHandle.Create(Module + ".primesLT"),
                H("Prime count with strict real cutoff"),
                StatementSource.FromAuthor(Disp(
                    Seq(Seq(Seq(Forall, Sp, F.Id("x"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("R")))), Comma, Sp),
                    Seq(new Formula.Apply(Seq(Operatorname, Grp(F.Id("primesLT"))), [F.Id("x")]), Sp, Eq, Sp, new
                    Formula.Apply(Seq(Seq(Operatorname, Grp(Seq(F.Id("Nat"), Dot, F.Id("primeCounting")))), Apos),
                    [new Formula.Apply(Seq(Operatorname, Grp(Seq(F.Id("Nat"), Dot, F.Id("ceil")))), [F.Id("x")])]))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In Lean the expression is Nat.primeCounting' of the natural ceiling of x, cast to the reals."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("prime-digits-primeapprox-log-two-half"),
                DeclarationHandle.Create(Module + ".log_two_half"),
                H("Lower bound on the logarithm of two"),
                StatementSource.FromAuthor(Disp(
                    Seq(new Formula.Fraction(D(1), D(2)), Sp, Lt, Sp, new Formula.Apply(Log, [D(2)])))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("This gives strict positivity of the logarithm by a quantitative margin."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("prime-digits-primeapprox-log-ten-bounds"),
                DeclarationHandle.Create(Module + ".log_ten_bounds"),
                H("Two bounds on the logarithm of ten"),
                StatementSource.FromAuthor(Disp(
                    Seq(Seq(D(2), Sp, Lt, Sp, new Formula.Apply(Log, [D(1, 0)])), Sp, Land, Sp, Seq(new
                    Formula.Apply(Log, [D(1, 0)]), Sp, Lt, Sp, D(3))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Both bounds are strict."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("prime-digits-primeapprox-primeapprox-le"),
                DeclarationHandle.Create(Module + ".primeApprox_le"),
                H("Inclusive prime-count approximation"),
                StatementSource.FromAuthor(Disp(
                    Seq(Seq(Seq(Forall, Sp, F.Id("x"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("R")))), Comma, Sp),
                    Seq(Seq(Seq(Operatorname, Grp(F.Id("PsiEstimate"))), Sp, Land, Sp, Seq(D(1), Sp, Leq, Sp,
                    F.Id("x"))), Sp, Longrightarrow, Sp, Seq(new Formula.Absolute(Seq(new
                    Formula.Apply(Seq(Operatorname, Grp(Seq(F.Id("Nat"), Dot, F.Id("primeCounting")))), [Seq(Lfloor,
                    Sp, F.Id("x"), Rfloor, Underscore, Grp(Seq(Mathbb, Grp(F.Id("N")))))]), Sp, Minus, Sp, new
                    Formula.Apply(Seq(Operatorname, Grp(F.Id("li"))), [F.Id("x")]))), Sp, Leq, Sp, Seq(D(1, 2, 0, 0,
                    0), Sp, Plus, Sp, Seq(Seq(D(4), Sp, Cdot, Sp, Seq(Sqrt, Grp(F.Id("x")))), Sp, Cdot, Sp, new
                    Formula.Apply(Log, [F.Id("x")])))))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The inclusive count is the real cast of Nat.primeCounting applied to the natural floor of x. It supplies the denominator estimate for the two-scale band."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("prime-digits-primeapprox"),
                DeclarationHandle.Create(Module + ".primeApprox"),
                H("Explicit prime counting"),
                StatementSource.FromAuthor(Disp(Statement())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("primesLT(x) counts primes strictly less than the real number x. li(x) is the integral of 1/log(t) from 2 to x for x at least 2, and is zero below 2.")),
                    Paragraph(Text("PsiEstimate is the bound |psi(x) - x| <= (7/8) sqrt(x) (log x)^2 for every real x at least 5000. The Chebyshev prime-power comparison transfers it to theta. Abel summation gives the inclusive estimate with constant 12000, and changing to the strict count costs at most one."))),
                DescribeRole.Theorem))));

    private static Formula Statement() =>
        Seq(Forall, Sp, F.Id("x"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("R"))), Comma, Sp,
            Seq(Seq(Seq(Operatorname, Grp(F.Id("PsiEstimate"))), Sp, Land, Sp, D(1), Sp, Leq, Sp, F.Id("x")),
            Sp, Longrightarrow, Sp, Seq(new Formula.Absolute(Seq(new Formula.Apply(Seq(Operatorname,
            Grp(F.Id("primesLT"))), [F.Id("x")]), Sp, Minus, Sp, new Formula.Apply(Seq(Operatorname,
            Grp(F.Id("li"))), [F.Id("x")]))), Sp, Leq, Sp, Seq(D(1, 2, 0, 0, 1), Sp, Plus, Sp, Seq(D(4), Sp,
            Cdot, Sp, Seq(Sqrt, Grp(F.Id("x"))), Sp, Cdot, Sp, Seq(Log, Open, F.Id("x"), Close))))));
}
