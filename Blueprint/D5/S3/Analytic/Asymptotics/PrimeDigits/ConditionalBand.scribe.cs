using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Asymptotics.PrimeDigits;

internal sealed class ConditionalBandDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/Asymptotics/PrimeDigits/ConditionalBand";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Digit/hyman2026leadingdigitsprimes");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "PsiEstimate is the bound |psi(x) - x| <= (7/8) sqrt(x) (log x)^2 for every real x at least 5000.",
        H("The band from the explicit Chebyshev estimate"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("prime-digits-conditionalband"),
                DeclarationHandle.Create(Module + ".strict_band_of_psiEstimate"),
                H("The band from the explicit Chebyshev estimate"),
                StatementSource.FromAuthor(Disp(Statement())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("PsiEstimate is the bound |psi(x) - x| <= (7/8) sqrt(x) (log x)^2 for every real x at least 5000.")),
                    Paragraph(Text("After normalization the two count errors are at most 5/(log N)^2 each. The ratio contributes a strict error less than 12/(log N)^2 and the change from log N to K(N) log(10) contributes at most 3/(K(N) log(10))^2."))),
                DescribeRole.Theorem))));

    private static Formula Statement() =>
        Seq(Seq(Operatorname, Grp(F.Id("PsiEstimate"))), Sp, Longrightarrow, Sp,
            Forall, Sp, F.Id("N"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("R"))), Comma, Sp,
            Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("N"))), Comma, Sp,
            D(1, 0), Caret, Grp(D(1, 9)), Sp, Leq, Sp, F.Id("N"), Sp, Land, Sp,
            D(1), Sp, Leq, Sp, F.Id("d"), Sp, Leq, Sp, D(9), Sp, Longrightarrow, Sp,
            Seq(Error(), Sp, Lt, Sp, LogarithmicBound()));

    private static Formula Error() =>
        new Formula.Absolute(Seq(
            new Formula.Fraction(new Formula.Apply(new Formula.Subscript(Pi, F.Id("d")), [F.Id("N")]),
                new Formula.Apply(Pi, [F.Id("N")])), Sp, Minus, Sp,
            new Formula.Apply(new Formula.Subscript(F.Id("P"), F.Id("d")), [Significand()]), Sp, Minus, Sp,
            new Formula.Fraction(new Formula.Apply(new Formula.Subscript(Phi, F.Id("d")), [Significand()]),
                Decade())));

    private static Formula Decade() => new Formula.Apply(F.Id("K"), [F.Id("N")]);

    private static Formula Significand() => new Formula.Apply(F.Id("eta"), [F.Id("N")]);

    private static Formula LogarithmicBound() =>
        new Formula.Fraction(D(1, 5), new Formula.Power(
            Seq(Open, Decade(), Sp, new Formula.Apply(Seq(Operatorname, Grp(F.Id("log"))), [D(1, 0)]),
                Close), D(2)));
}
