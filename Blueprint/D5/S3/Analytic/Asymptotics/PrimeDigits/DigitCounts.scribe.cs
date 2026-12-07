using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Asymptotics.PrimeDigits;

internal sealed class DigitCountsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/Asymptotics/PrimeDigits/DigitCounts";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The numerator counts natural primes p with p at most N and with the specified leading digit. The strict cutoff splits into disjoint half-open digit intervals. The possible prime exactly at N contributes at most one.",
        H("Inclusive prime counts by leading digit"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("prime-digits-digitcounts-primeleading"),
                DeclarationHandle.Create(Module + ".primeLeading"),
                H("Inclusive leading-digit prime count"),
                StatementSource.FromAuthor(Disp(
                    Seq(Seq(Seq(Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("N")))), Comma, Sp),
                    Seq(Seq(Forall, Sp, F.Id("N"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("R")))), Comma, Sp),
                    Seq(new Formula.Apply(Seq(Operatorname, Grp(F.Id("primeLeading"))), [F.Id("d"), F.Id("N")]), Sp,
                    Eq, Sp, new Formula.Apply(Seq(Operatorname, Grp(Seq(F.Id("Nat"), Dot, F.Id("count")))),
                    [Seq(Parenthesized(Seq(F.Id("p"), Sp, Mapsto, Sp, Seq(new
                    Formula.Apply(Seq(Operatorname, Grp(Seq(F.Id("Nat"), Dot, F.Id("Prime")))), [F.Id("p")]), Sp,
                    Land, Sp, Seq(F.Id("p"), Sp, InMacro, Sp, new Formula.Apply(Seq(Operatorname,
                    Grp(F.Id("digitSet"))), [F.Id("d")])))))), Seq(Seq(Lfloor, Sp, F.Id("N"), Rfloor, Underscore,
                    Grp(Seq(Mathbb, Grp(F.Id("N"))))), Sp, Plus, Sp, D(1))]))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Nat.count runs over natural p below the stated limit. The membership test casts p to the reals, and the count is cast to the reals."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("prime-digits-digitcounts-low"),
                DeclarationHandle.Create(Module + ".low"),
                H("Lower endpoint of a digit cell"),
                StatementSource.FromAuthor(Disp(
                    Seq(Seq(Seq(Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("N")))), Comma, Sp),
                    Seq(Seq(Forall, Sp, F.Id("j"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("N")))), Comma, Sp),
                    Seq(new Formula.Apply(Seq(Operatorname, Grp(F.Id("low"))), [F.Id("d"), F.Id("j")]), Sp, Eq, Sp,
                    Seq(F.Id("d"), Sp, Cdot, Sp, new Formula.Power(D(1, 0), F.Id("j"))))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The digit is cast to the reals and j is a natural exponent."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("prime-digits-digitcounts-high"),
                DeclarationHandle.Create(Module + ".high"),
                H("Upper endpoint clipped at the cutoff"),
                StatementSource.FromAuthor(Disp(
                    Seq(Seq(Seq(Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("N")))), Comma, Sp),
                    Seq(Seq(Forall, Sp, F.Id("j"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("N")))), Comma, Sp),
                    Seq(Seq(Forall, Sp, F.Id("N"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("R")))), Comma, Sp),
                    Seq(new Formula.Apply(Seq(Operatorname, Grp(F.Id("high"))), [F.Id("d"), F.Id("j"), F.Id("N")]),
                    Sp, Eq, Sp, new Formula.Apply(Seq(Operatorname, Grp(F.Id("max"))), [new
                    Formula.Apply(Seq(Operatorname, Grp(F.Id("low"))), [F.Id("d"), F.Id("j")]), new
                    Formula.Apply(Seq(Operatorname, Grp(F.Id("min"))), [F.Id("N"), Seq(Parenthesized(Seq(F.Id("d"),
                    Sp, Plus, Sp, D(1))), Sp, Cdot, Sp, new Formula.Power(D(1, 0), F.Id("j")))])]))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Cutting off at N never puts the end below low(d,j)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("prime-digits-digitcounts-clipped"),
                DeclarationHandle.Create(Module + ".clipped"),
                H("Half-open interval clipped at the cutoff"),
                StatementSource.FromAuthor(Disp(
                    Seq(Seq(Seq(Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("N")))), Comma, Sp),
                    Seq(Seq(Forall, Sp, F.Id("j"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("N")))), Comma, Sp),
                    Seq(Seq(Forall, Sp, F.Id("N"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("R")))), Comma, Sp),
                    Seq(new Formula.Apply(Seq(Operatorname, Grp(F.Id("clipped"))), [F.Id("d"), F.Id("j"),
                    F.Id("N")]), Sp, Eq, Sp, new Formula.Apply(Seq(Operatorname, Grp(F.Id("Ico"))), [new
                    Formula.Apply(Seq(Operatorname, Grp(F.Id("low"))), [F.Id("d"), F.Id("j")]), new
                    Formula.Apply(Seq(Operatorname, Grp(F.Id("high"))), [F.Id("d"), F.Id("j"), F.Id("N")])]))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The interval is empty when its endpoints coincide."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("prime-digits-digitcounts"),
                DeclarationHandle.Create(Module + ".leading_count_approx"),
                H("Inclusive prime counts by leading digit"),
                StatementSource.FromAuthor(Disp(Statement())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The numerator counts natural primes p with p at most N and with the specified leading digit. The strict cutoff splits into disjoint half-open digit intervals. The possible prime exactly at N contributes at most one.")),
                    Paragraph(Text("Subtract strict prime counts at the endpoints of each interval and apply the explicit prime-count error. The square-root errors over the complete decades form a geometric sum, and a separate bound covers the current partial decade."))),
                DescribeRole.Theorem))));

    private static Formula Parenthesized(Formula formula) => Seq(Open, formula, Close);

    private static Formula Statement() =>
        Seq(Seq(Seq(Forall, Sp, F.Id("N"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("R")))), Comma,
        Sp), Seq(Seq(Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("N")))), Comma,
        Sp), Seq(Seq(Seq(Operatorname, Grp(F.Id("PsiEstimate"))), Sp, Land, Sp, Seq(Seq(D(1), Sp,
        Leq, Sp, F.Id("d")), Sp, Land, Sp, Seq(F.Id("d"), Sp, Leq, Sp, D(9))), Sp, Land, Sp,
        Seq(D(2), Sp, Leq, Sp, F.Id("N")), Sp, Land, Sp, Seq(D(3, 8), Sp, Leq, Sp, new
        Formula.Apply(Log, [F.Id("N")]))), Sp, Longrightarrow, Sp, Seq(new Formula.Absolute(Seq(new
        Formula.Apply(Seq(Operatorname, Grp(F.Id("primeLeading"))), [F.Id("d"), F.Id("N")]), Sp,
        Minus, Sp, Seq(Int, Underscore, Grp(D(2)), Caret, Grp(F.Id("N")), Sp, new
        Formula.Fraction(new Formula.Apply(Seq(Operatorname, Grp(F.Id("weight"))), [F.Id("d"),
        F.Id("t")]), new Formula.Apply(Log, [F.Id("t")])), Sp, F.Id("d"), F.Id("t")))), Sp, Leq,
        Sp, Seq(Seq(Seq(D(2, 0), Sp, Cdot, Sp, new Formula.Apply(Log, [F.Id("N")])), Sp, Cdot, Sp,
        Seq(Sqrt, Grp(F.Id("N")))), Sp, Plus, Sp, Seq(D(5, 0, 0, 0, 0), Sp, Cdot, Sp, new
        Formula.Apply(Log, [F.Id("N")]))))));
}
