using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Asymptotics.PrimeDigits;

internal sealed class PrimeApproxDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/Asymptotics/PrimeDigits/PrimeApprox";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "PrimesBelow(x) counts primes strictly less than the real number x. I(x) is the integral of 1/log(t) from 2 to x for x at least 2, and is zero below 2.",
        H("Explicit prime counting"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("prime-digits-primeapprox"),
                DeclarationHandle.Create(Module + ".primeApprox"),
                H("Explicit prime counting"),
                StatementSource.FromAuthor(Disp(Statement())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("PrimesBelow(x) counts primes strictly less than the real number x. I(x) is the integral of 1/log(t) from 2 to x for x at least 2, and is zero below 2.")),
                    Paragraph(Text("PsiEstimate is the bound |psi(x) - x| <= (7/8) sqrt(x) (log x)^2 for every real x at least 5000. The Chebyshev prime-power comparison transfers it to theta. Abel summation gives the inclusive estimate with constant 12000, and changing to the strict count costs at most one."))),
                DescribeRole.Theorem))));

    private static Formula Statement() =>
        Seq(Forall, Sp, F.Id("x"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("R"))), Comma, Sp,
            Seq(Seq(Seq(Operatorname, Grp(F.Id("PsiEstimate"))), Sp, Land, Sp, D(1), Sp, Leq, Sp, F.Id("x")),
            Sp, Longrightarrow, Sp, Seq(new Formula.Absolute(Seq(new Formula.Apply(Seq(Operatorname,
            Grp(F.Id("PrimesBelow"))), [F.Id("x")]), Sp, Minus, Sp, new Formula.Apply(Seq(Operatorname,
            Grp(F.Id("I"))), [F.Id("x")]))), Sp, Leq, Sp, Seq(D(1, 2, 0, 0, 1), Sp, Plus, Sp, Seq(D(4), Sp,
            Cdot, Sp, Seq(Sqrt, Grp(F.Id("x"))), Sp, Cdot, Sp, Seq(Log, Open, F.Id("x"), Close))))));
}
