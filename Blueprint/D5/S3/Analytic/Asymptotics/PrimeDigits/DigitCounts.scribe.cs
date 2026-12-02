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
                DescribeId.Create("prime-digits-digitcounts"),
                DeclarationHandle.Create(Module + ".leading_count_approx"),
                H("Inclusive prime counts by leading digit"),
                StatementSource.FromAuthor(Disp(Statement())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The numerator counts natural primes p with p at most N and with the specified leading digit. The strict cutoff splits into disjoint half-open digit intervals. The possible prime exactly at N contributes at most one.")),
                    Paragraph(Text("Subtract strict prime counts at the endpoints of each interval and apply the explicit prime-count error. The square-root errors over the complete decades form a geometric sum, and a separate bound covers the current partial decade."))),
                DescribeRole.Theorem))));

    private static Formula Statement() =>
        Seq(Forall, Sp, F.Id("N"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("R"))), Comma, Sp, Seq(Forall, Sp,
            F.Id("d"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("N"))), Comma, Sp, Seq(Seq(Seq(Operatorname,
            Grp(F.Id("PsiEstimate"))), Sp, Land, Sp, Seq(D(1), Sp, Leq, Sp, F.Id("d"), Sp, Leq, Sp, D(9)), Sp,
            Land, Sp, Seq(D(2), Sp, Leq, Sp, F.Id("N")), Sp, Land, Sp, Seq(D(3, 8), Sp, Leq, Sp, Seq(Log, Open,
            F.Id("N"), Close))), Sp, Longrightarrow, Sp, Seq(new Formula.Absolute(Seq(new Formula.Apply(new
            Formula.Subscript(Pi, F.Id("d")), [F.Id("N")]), Sp, Minus, Sp, Seq(Int, Underscore, Grp(D(2)),
            Caret, Grp(F.Id("N")), Sp, new Formula.Fraction(new Formula.Apply(new Formula.Subscript(F.Id("w"),
            F.Id("d")), [F.Id("t")]), Seq(Log, Open, F.Id("t"), Close)), Sp, F.Id("d"), F.Id("t")))), Sp, Leq,
            Sp, Seq(Seq(D(2, 0), Sp, Cdot, Sp, Seq(Log, Open, F.Id("N"), Close), Sp, Cdot, Sp, Seq(Sqrt,
            Grp(F.Id("N")))), Sp, Plus, Sp, Seq(D(5, 0, 0, 0, 0), Sp, Cdot, Sp, Seq(Log, Open, F.Id("N"),
            Close)))))));
}
