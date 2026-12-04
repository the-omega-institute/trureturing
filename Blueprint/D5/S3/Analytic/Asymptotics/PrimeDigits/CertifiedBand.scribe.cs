using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Asymptotics.PrimeDigits;

internal sealed class CertifiedBandDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/Asymptotics/PrimeDigits/CertifiedBand";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Digit/hyman2026leadingdigitsprimes");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The cutoff N is real and both prime counts include a prime at N. The decade is K(N) = floor(log base ten of N) and the significand is eta(N) = N/10^K(N).",
        H("Hyman's explicit two-scale band"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("prime-digits-certifiedband"),
                DeclarationHandle.Create(Module + ".strict_band"),
                H("Hyman's explicit two-scale band"),
                StatementSource.FromAuthor(Disp(Statement())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The cutoff N is real and both prime counts include a prime at N. The decade is K(N) = floor(log base ten of N) and the significand is eta(N) = N/10^K(N).")),
                    Paragraph(Text("With m = floor(eta) and f = eta - m, put g = 1(d < m) + f 1(d = m), D = 1/9 + g, A = (d+1) log(d+1) - d log(d), B = eta log(eta) - m log(m), and c = (10/9 - A/log(10))/9. Then E = 1/9 + c log(10) + (1-A) 1(d < m) + (f-B) 1(d = m). The coefficients are P = (1+9g)/(9 eta) and Phi = (P/log(10)) (E/D - (1-log(eta))).")),
                    Paragraph(Text("The frozen riemannHypothesis theorem supplies the hypothesis of the repository's Schoenfeld estimate. The resulting pointwise bound on Chebyshev psi gives the logarithmic-scale error bound. The comparison log(10) > 2.3 gives the strict band with constant 3."))),
                DescribeRole.Theorem))));

    private static Formula Statement() =>
        Seq(Forall, Sp, F.Id("N"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("R"))), Comma, Sp,
            Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("N"))), Comma, Sp,
            D(1, 0), Caret, Grp(D(1, 9)), Sp, Leq, Sp, F.Id("N"), Sp, Land, Sp,
            D(1), Sp, Leq, Sp, F.Id("d"), Sp, Leq, Sp, D(9), Sp, Longrightarrow, Sp,
            Seq(Error(), Sp, Lt, Sp, LogarithmicBound(), Sp, Land, Sp, Error(), Sp, Lt, Sp,
                new Formula.Fraction(D(3), new Formula.Power(Decade(), D(2)))));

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
