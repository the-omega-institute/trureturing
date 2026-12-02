using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Asymptotics.PrimeDigits;

internal sealed class IntegralExpansionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/Asymptotics/PrimeDigits/IntegralExpansion";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Split the normalized integral at exp(-W/2). Above that point the reciprocal logarithm has a quadratic remainder controlled by the second logarithmic moment, whose unweighted integral over (0,1] is 2. The lower part is controlled by exponential bounds.",
        H("The first two logarithmic moments"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("prime-digits-integralexpansion"),
                DeclarationHandle.Create(Module + ".normalizedIntegralExpansion"),
                H("The first two logarithmic moments"),
                StatementSource.FromAuthor(Disp(Statement())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Split the normalized integral at exp(-W/2). Above that point the reciprocal logarithm has a quadratic remainder controlled by the second logarithmic moment, whose unweighted integral over (0,1] is 2. The lower part is controlled by exponential bounds."))),
                DescribeRole.Theorem))));

    private static Formula Statement() =>
        Seq(Forall, Sp, F.Id("W"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("R"))), Comma, Sp, Seq(Forall, Sp,
            F.Id("w"), Sp, InMacro, Sp, Seq(Seq(Mathbb, Grp(F.Id("R"))), Sp, To, Sp, Seq(Mathbb,
            Grp(F.Id("R")))), Comma, Sp, Seq(Seq(D(3, 8), Sp, Leq, Sp, F.Id("W"), Sp, Land, Sp, new
            Formula.Apply(Seq(Operatorname, Grp(F.Id("Measurable"))), [F.Id("w")]), Sp, Land, Sp, Seq(Forall,
            Sp, F.Id("u"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("R"))), Comma, Sp, Seq(D(0), Sp, Leq, Sp, new
            Formula.Apply(F.Id("w"), [F.Id("u")]), Sp, Leq, Sp, D(1)))), Sp, Longrightarrow, Sp, Seq(new
            Formula.Absolute(Seq(Seq(F.Id("W"), Sp, Cdot, Sp, Seq(Int, Underscore, Grp(new
            Formula.Fraction(D(2), new Formula.Apply(Exp, [F.Id("W")]))), Caret, Grp(D(1)), Sp, new
            Formula.Fraction(new Formula.Apply(F.Id("w"), [F.Id("u")]), Seq(Log, Open, Seq(new
            Formula.Apply(Exp, [F.Id("W")]), Sp, Cdot, Sp, F.Id("u")), Close)), Sp, F.Id("d"), F.Id("u"))), Sp,
            Minus, Sp, Seq(Int, Underscore, Grp(D(0)), Caret, Grp(D(1)), Sp, new Formula.Apply(F.Id("w"),
            [F.Id("u")]), Sp, F.Id("d"), F.Id("u")), Sp, Minus, Sp, new Formula.Fraction(Seq(Int, Underscore,
            Grp(D(0)), Caret, Grp(D(1)), Sp, Seq(new Formula.Apply(F.Id("w"), [F.Id("u")]), Sp, Cdot, Sp,
            Seq(Open, Minus, Seq(Log, Open, F.Id("u"), Close), Close)), Sp, F.Id("d"), F.Id("u")), F.Id("W")))),
            Sp, Leq, Sp, new Formula.Fraction(D(9), Seq(D(2), Sp, Cdot, Sp, new Formula.Power(F.Id("W"),
            D(2))))))));
}
