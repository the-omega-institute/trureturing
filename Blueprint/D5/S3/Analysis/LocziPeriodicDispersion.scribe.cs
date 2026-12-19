using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analysis;

internal sealed class LocziPeriodicDispersionDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Analysis/locziketcheson2026effective");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The string potential bound gives the Lóczi–Ketcheson dispersion inequality.",
        H("The Lóczi–Ketcheson dispersion inequality"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("loczi-ketcheson-dispersion"),
                DeclarationHandle.Create("D5/S3/Analysis/LocziPeriodicDispersion.result"),
                H("The second acoustic dispersion coefficient"),
                StatementSource.FromAuthor(Disp(Statement())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The integrals are oriented Lebesgue integrals. The primitive law "
                        + "makes p locally absolutely continuous and gives p prime equal to 1 minus w "
                        + "almost everywhere. Since p is the derivative of the periodic v, "
                        + "p has the same period. Integrating the primitive law over that period "
                        + "gives unit mass for w. The law also applies to densities with jumps, including layers.")),
                    Paragraph(Text("Remark 13.5 supplies the two coefficient formulas in the normalized "
                        + "string coordinate. Theorem 11.9 and the extension stated immediately after it "
                        + "identify the coefficients with those of the acoustic Bloch branch. The formal "
                        + "statement takes both formulas as hypotheses.")),
                    Paragraph(Text("The one-sided bound on increments of p gives the estimate A squared "
                        + "at most five times B. On an interval of increasing potential starting at a zero "
                        + "of p, its slope is bounded by the square root of twice its rise. Comparing "
                        + "the integral of the linearized inequality with a polynomial in this square "
                        + "root gives a nonnegative integral. Reflection treats decreasing intervals. "
                        + "A compact minimum argument combines the intervals even when the zeros of p "
                        + "accumulate.")),
                    Paragraph(Text("Integration by parts writes A as the weighted mean of v. The "
                        + "variance with respect to w then bounds A squared by C, with equality only "
                        + "for a constant potential. The zero-mean homogeneous potential gives equality "
                        + "in the coefficient bound, with both coefficients zero."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("loczi-ketcheson-2026-periodic-dispersion-coefficient"),
                    ResolutionKind.Proved)))));

    private static Formula X(string name) => F.Id(name);
    private static Formula Call(string name, Formula argument) => new Formula.Apply(X(name), [argument]);
    private static Formula AtX(string name) => Call(name, X("x"));
    private static Formula R(byte index) => new Formula.Subscript(X("r"), D(index));
    private static Formula Sq(Formula value) => new Formula.Power(value, D(2));
    private static Formula Real => Seq(Mathbb, Grp(X("R")));
    private static Formula AlmostEverywhere => Seq(F.Text, Grp(X("a"), Dot, X("e"), Dot));
    private static Formula Integral(Formula low, Formula high, Formula value) =>
        Seq(Int, Underscore, Grp(low), Caret, Grp(high), Sp, value, Thin, X("d"), X("x"));
    private static Formula UnitIntegral(Formula value) => Integral(D(0), D(1), value);
    private static Formula Equal(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);

    private static Formula Moments() =>
        Seq(Equal(X("A"), UnitIntegral(Sq(AtX("p")))), Comma, Quad, Sp,
            Equal(X("B"), UnitIntegral(Sq(AtX("v")))), Comma, Quad, Sp,
            Equal(X("C"), UnitIntegral(Seq(AtX("w"), Sp, Sq(AtX("v"))))));

    private static Formula Statement()
    {
        var localL1 = Seq(X("L"), Underscore, Grp(Mathrm, Grp(X("loc"))), Caret, Grp(D(1)),
            Open, Real, Close);
        var periodic = Equal(Call("v", Seq(X("x"), Plus, D(1))), AtX("v"));
        var derivative = Equal(Seq(X("v"), Apos, Open, X("x"), Close), AtX("p"));
        var primitive = Equal(Seq(Call("p", X("b")), Minus, Call("p", X("a"))),
            Integral(X("a"), X("b"), Seq(Open, D(1), Minus, AtX("w"), Close)));
        var coefficientBound = Seq(new Formula.Fraction(D(2), D(5)), Sp, Sq(R(1)));
        return new Formula.Aligned([
            Seq(Amp, Forall, Sp, X("w"), Comma, X("v"), Comma, X("p"), Colon, Real, Sp, To,
                Sp, Real, Comma, Quad, Sp, R(1), Comma, R(2), Sp, InMacro, Sp,
                Real, Comma),
            Seq(Amp, Moments(), Comma),
            Seq(Amp, Open, X("w"), Sp, InMacro, Sp, localL1, Sp, Land, Sp,
                AtX("w"), Gt, D(0), Thin, AlmostEverywhere, Sp, Land),
            Seq(Amp, Open, Forall, Sp, X("x"), Sp, InMacro, Sp, Real, Comma, Sp,
                periodic, Sp, Land, Sp, derivative, Close,
                Sp, Land, Sp, Equal(UnitIntegral(AtX("v")), D(0)), Sp, Land),
            Seq(Amp, Open, Forall, Sp, X("a"), Comma, X("b"), Sp, InMacro, Sp, Real,
                Comma, Sp, primitive, Close, Sp, Land),
            Seq(Amp, Equal(R(1), Seq(Minus, X("A"))), Sp, Land, Sp,
                Equal(R(2), Seq(D(2), Sq(X("A")), Minus, D(3), X("B"), Minus, X("C"))), Close),
            Seq(Amp, Quad, Implies, Sp, R(2), Sp, Leq, Sp, coefficientBound,
                Sp, Land, Sp, Open, Equal(R(2), coefficientBound), Sp, Iff, Sp,
                Equal(AtX("w"), D(1)), Thin, AlmostEverywhere, Close)
        ]);
    }
}
