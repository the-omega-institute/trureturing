using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.DiophantineApproximation;

internal sealed class PellIntervalStreamDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Arith/DiophantineApproximation/PellIntervalStream";

    public DocumentDefinition Create()
    {
        Formula k = F.Id("k");
        Formula n = F.Id("n");
        Formula r = F.Id("r");
        Formula V = F.Id("V");
        Formula W = F.Id("W");
        Formula width = C("width", C("W", k));
        Formula nextWidth = C("width", C("W", Plus(k, D(1))));
        Formula upperBound = Frac(D(1), Times(D(2), Pow(D(5), k)));
        Formula lowerBound = Frac(D(1), Times(D(1, 0), Pow(D(6), k)));
        Formula outside = Not(C("mem", r, C("W", k)));
        return DocumentDefinition.Create(ScribeNode.Create(
            "Widths of the Pell intervals around √2, a level by which each rational has left, the square.",
            H("The Pell intervals around the square root of two"),
            Blocks(
                Paragraph(Text("Write (1 + √2)^(k+1) = p(k) + q(k)√2 with natural numbers p(k) and q(k), so that q starts with 1, 2, 5, 12. At level k the interval W(k) runs from the smaller to the larger of the two ratios p(k)/q(k) and p(k+1)/q(k+1). It is the case D = 2, a = b = 1 of the intervals of quadratic powers. Ratios are exact and are compared by value.")),
                Paragraph(Text("A sequence of intervals satisfies rate when the width at every level k has absolute value at most 2^-k. It is dyadic when it is also ordered and nested. The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("dyadic-with-exact-widths", "dyadic_with_exact_widths", "Nested intervals with exact widths",
                    And(C("dyadic", W), All(k, Eq(width, Frac(D(1), Times(C("q", k), C("q", Plus(k, D(1)))))))),
                    "The widths start with 1/2, 1/10, 1/60.",
                    "These are Omega.RatioInterval.Pell.isDyadic_pell and width_pell."),
                Law("pell-width-bounds", "width_bounds", "Sharp bounds for the widths",
                    All(k, And(Le(width, upperBound), Same(Eq(width, upperBound), Le(k, D(1))),
                        Le(lowerBound, nextWidth), Same(Eq(lowerBound, nextWidth), Le(k, D(1))))),
                    "The upper bound is attained exactly at the levels 0 and 1, the lower bound exactly at the levels 1 and 2 of W.",
                    "These are Omega.RatioInterval.Pell.width_pell_le and le_width_pell."),
                Law("rational-leaves", "rational_leaves", "Every fraction has left by a computable level",
                    All(Vars(r, k, n), If(Eq(n, C("den", r)), And(If(Lt(n, C("q", k)), outside), If(Le(n, k), outside),
                        If(Lt(Times(D(3), Pow(n, D(2))), Times(D(2), Pow(D(5), k))), outside)))),
                    "Here r is any fraction with positive denominator den(r), and mem says that a ratio lies between the endpoints, which are included. Since the intervals are nested, a ratio outside level k is outside every later level. The first condition reads the sequence q, the second needs no computation, and the third holds from a level on that grows only with the logarithm of n.",
                    "These are Omega.RatioInterval.Pell.not_mem_pell, not_mem_pell_of_le and not_mem_pell_of_power."),
                Law("square-meets-two", "square_meets_two", "The squared intervals contain two",
                    And(C("dyadic", V), All(k, And(Eq(C("lower", V, k), Pow(C("lower", W, Plus(k, D(1))), D(2))), Eq(C("upper", V, k), Pow(C("upper", W, Plus(k, D(1))), D(2))),
                            Le(C("width", C("V", k)), Frac(D(3), Times(D(1, 0), Pow(D(5), k)))))),
                        C("overlap", V, C("const", D(2))), Not(C("rate", Times(W, W)))),
                    "The interval V(k) is the product of W(k+1) with itself. The clause on overlap says that 2 lies in every V(k). The last clause says that the products of W(k) with itself, read without the shift by one level, do not have widths of at most 2^-k at every level.",
                    "These are Omega.RatioInterval.Pell.isDyadic_square, square_same, abs_width_square_le, overlap_square and square_needs_shift."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Not(Formula body) => new Formula.Not(Grp(Seq(Open, body, Close)));
    private static Formula Plus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Times(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Pow(Formula left, Formula right) => new Formula.Power(left, right);
    private static Formula Frac(Formula top, Formula bottom) => new Formula.Fraction(top, bottom);
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
