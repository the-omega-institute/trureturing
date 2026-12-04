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
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("hyman-2026-explicit-two-scale-band"),
                    ResolutionKind.Proved)))));

    private static Formula Statement() =>
        Seq(Seq(Seq(Forall, Sp, F.Id("N"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("R")))), Comma,
        Sp), Seq(Seq(Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("N")))), Comma,
        Sp), Seq(Seq(Seq(new Formula.Power(D(1, 0), D(1, 9)), Sp, Leq, Sp, F.Id("N")), Sp, Land,
        Sp, Seq(Seq(D(1), Sp, Leq, Sp, F.Id("d")), Sp, Land, Sp, Seq(F.Id("d"), Sp, Leq, Sp,
        D(9)))), Sp, Longrightarrow, Sp, Seq(Parenthesized(Seq(new Formula.Absolute(Seq(Seq(new
        Formula.Fraction(new Formula.Apply(Seq(Operatorname, Grp(F.Id("primeLeading"))),
        [F.Id("d"), F.Id("N")]), new Formula.Apply(Seq(Operatorname, Grp(Seq(F.Id("Nat"), Dot,
        F.Id("cast")))), [new Formula.Apply(Seq(Operatorname, Grp(Seq(F.Id("Nat"), Dot,
        F.Id("primeCounting")))), [Seq(Lfloor, Sp, F.Id("N"), Rfloor, Underscore, Grp(Seq(Mathbb,
        Grp(F.Id("N")))))])])), Sp, Minus, Sp, new Formula.Apply(F.Id("P"), [F.Id("d"), new
        Formula.Apply(Seq(Operatorname, Grp(F.Id("eta"))), [F.Id("N")])])), Sp, Minus, Sp, new
        Formula.Fraction(new Formula.Apply(Phi, [F.Id("d"), new Formula.Apply(Seq(Operatorname,
        Grp(F.Id("eta"))), [F.Id("N")])]), new Formula.Apply(F.Id("K"), [F.Id("N")])))), Sp, Lt,
        Sp, new Formula.Fraction(D(1, 5), new Formula.Power(Parenthesized(Seq(new
        Formula.Apply(F.Id("K"), [F.Id("N")]), Sp, Cdot, Sp, new Formula.Apply(Log, [D(1, 0)]))),
        D(2))))), Sp, Land, Sp, Parenthesized(Seq(new Formula.Absolute(Seq(Seq(new
        Formula.Fraction(new Formula.Apply(Seq(Operatorname, Grp(F.Id("primeLeading"))),
        [F.Id("d"), F.Id("N")]), new Formula.Apply(Seq(Operatorname, Grp(Seq(F.Id("Nat"), Dot,
        F.Id("cast")))), [new Formula.Apply(Seq(Operatorname, Grp(Seq(F.Id("Nat"), Dot,
        F.Id("primeCounting")))), [Seq(Lfloor, Sp, F.Id("N"), Rfloor, Underscore, Grp(Seq(Mathbb,
        Grp(F.Id("N")))))])])), Sp, Minus, Sp, new Formula.Apply(F.Id("P"), [F.Id("d"), new
        Formula.Apply(Seq(Operatorname, Grp(F.Id("eta"))), [F.Id("N")])])), Sp, Minus, Sp, new
        Formula.Fraction(new Formula.Apply(Phi, [F.Id("d"), new Formula.Apply(Seq(Operatorname,
        Grp(F.Id("eta"))), [F.Id("N")])]), new Formula.Apply(F.Id("K"), [F.Id("N")])))), Sp, Lt,
        Sp, new Formula.Fraction(D(3), new Formula.Power(new Formula.Apply(F.Id("K"), [F.Id("N")]),
        D(2))))))));

    private static Formula Parenthesized(Formula formula) => Seq(Open, formula, Close);
}
