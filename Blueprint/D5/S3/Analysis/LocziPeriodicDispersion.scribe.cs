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
                StatementSource.FromAuthor(Disp(Seq(CoefficientBound(), Comma, Sp, Moments()))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Let w, v and p be real functions on the real line. The density w is "
                        + "continuous and strictly positive with integral one over the unit interval. The "
                        + "potential v is one-periodic with integral zero over the same interval. At every "
                        + "real point v has derivative p and p has derivative 1 minus w. These identities "
                        + "also imply that p and w are one-periodic.")),
                    Paragraph(Text("For any two real coefficients, the displayed implication uses A, B "
                        + "and C as defined in the display. Remark 13.5 identifies the two coefficient formulas "
                        + "in the normalized string coordinate. Theorem 11.9 identifies the paper's "
                        + "coefficients with those of the acoustic Bloch branch.")),
                    Paragraph(Text("The curvature bound p prime at most one gives the estimate A squared "
                        + "at most five times B. On an interval of increasing potential starting at a zero "
                        + "of p, its slope is bounded by the square root of twice its rise. Comparing "
                        + "the integral of the linearized inequality with a polynomial in this square "
                        + "root gives a nonnegative integral. Reflection treats decreasing intervals. "
                        + "A compact minimum argument combines the intervals even when the zeros of p "
                        + "accumulate.")),
                    Paragraph(Text("Integration by parts writes A as the weighted mean of v. The "
                        + "variance with respect to w then bounds A squared by C. Substituting the two "
                        + "moment inequalities into the coefficient identities gives the displayed bound."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("loczi-ketcheson-2026-periodic-dispersion-coefficient"),
                    ResolutionKind.Proved)))));

    private static Formula X(string name) => F.Id(name);
    private static Formula Call(string name) => new Formula.Apply(X(name), [X("x")]);
    private static Formula R(byte index) => new Formula.Subscript(X("r"), D(index));
    private static Formula Sq(Formula value) => new Formula.Power(value, D(2));
    private static Formula Integral(Formula value) =>
        Seq(Int, Underscore, Grp(D(0)), Caret, Grp(D(1)), Sp, value, Thin, X("d"), X("x"));
    private static Formula Equal(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);

    private static Formula Moments() =>
        Seq(Equal(X("A"), Integral(Sq(Call("p")))), Comma, Sp,
            Equal(X("B"), Integral(Sq(Call("v")))), Comma, Sp,
            Equal(X("C"), Integral(Seq(Call("w"), Sp, Sq(Call("v"))))));

    private static Formula CoefficientBound()
    {
        var first = Equal(R(1), Seq(Minus, X("A")));
        var second = Equal(R(2), Seq(D(2), Sq(X("A")), Minus, D(3), X("B"), Minus, X("C")));
        var bound = new Formula.Relation(R(2), FormulaRelationOperator.LessThanOrEqual,
            Seq(new Formula.Fraction(D(2), D(5)), Sp, Sq(R(1))));
        return new Formula.Logic(Seq(Open, first, Sp, Land, Sp, second, Close),
            FormulaLogicOperator.Implies, bound);
    }
}
