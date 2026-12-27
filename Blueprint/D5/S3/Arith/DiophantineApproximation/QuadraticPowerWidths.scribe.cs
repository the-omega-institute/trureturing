using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.DiophantineApproximation;

internal sealed class QuadraticPowerWidthsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Arith/DiophantineApproximation/QuadraticPowerWidths";

    public DocumentDefinition Create()
    {
        Formula a = F.Id("a");
        Formula b = F.Id("b");
        Formula c = F.Id("c");
        Formula k = F.Id("k");
        Formula r = F.Id("r");
        Formula p = F.Id("p");
        Formula q = F.Id("q");
        Formula big = F.Id("D");
        Formula W = F.Id("W");
        Formula setting = And(Eq(Plus(Pow(a, D(2)), c), Times(big, Pow(b, D(2)))), Lt(D(0), a), Lt(D(0), c));
        Formula width = C("width", C("W", k));
        Formula nextWidth = C("width", C("W", Plus(k, D(1))));
        Formula four = Times(D(4), Pow(a, D(2)));
        Formula twoAb = Times(Times(D(2), a), b);
        Formula upperBound = Frac(Pow(c, Plus(k, D(1))), Times(twoAb, Pow(Plus(four, c), k)));
        Formula lowerBound = Frac(Pow(c, Plus(k, D(2))), Times(Times(twoAb, Plus(four, c)), Pow(Plus(four, Times(D(2), c)), k)));
        return DocumentDefinition.Create(ScribeNode.Create(
            "Exact widths, sharp bounds and the 2^-k rate for the intervals of powers of a + b√D.",
            H("Widths of the intervals between quadratic power fractions"),
            Blocks(
                Paragraph(Text("For natural numbers D, a and b write (a + b√D)^(k+1) = p(k) + q(k)√D with natural numbers p(k) and q(k). At level k the interval W(k) runs from the smaller to the larger of the two ratios p(k)/q(k) and p(k+1)/q(k+1). Ratios are exact and are compared by value. The sequence W is dyadic when it is ordered and nested and the width of W(k) is at most 2^-k at every level k.")),
                Paragraph(Text("The natural number c with a² + c = Db² is assumed to be positive, and so is a. The recurrence of p and q, the nesting of the fractions and the bounds for the products q(k)q(k+1) are the subject of the module on the intervals of quadratic powers; here the widths are statements about ratios.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("nested-with-exact-widths", "nested_with_exact_widths", "Nested intervals with exact widths around the root",
                    All(Vars(big, a, b, c), If(setting,
                        And(C("ordered", W), C("nested", W), All(k, And(
                            Eq(width, Frac(Times(b, Pow(c, Plus(k, D(1)))), Times(C("q", k), C("q", Plus(k, D(1)))))),
                            Le(Pow(C("lower", W, k), D(2)), big), Le(big, Pow(C("upper", W, k), D(2)))))))),
                    "The last two inequalities say that the product of W(k) with itself overlaps the interval [D, D], which is how the Lean statement expresses that D lies between the squares of the endpoints.",
                    "These are Omega.RatioInterval.QuadraticPowers.ordered_interval, nested_interval, width_interval and overlap_square."),
                Law("width-upper-bound", "width_upper_bound", "A sharp upper bound for the widths",
                    All(Vars(big, a, b, c, k), If(setting, And(Le(width, upperBound), Same(Eq(width, upperBound), Le(k, D(1)))))),
                    "Equality holds exactly at the levels 0 and 1. The bound is the product of c/(2ab) and the k-th power of c/(4a² + c), which is smaller than one because a > 0.",
                    "This is Omega.RatioInterval.QuadraticPowers.width_interval_le."),
                Law("width-lower-bound", "width_lower_bound", "A sharp lower bound for the widths",
                    All(Vars(big, a, b, c, k), If(setting, And(Le(lowerBound, nextWidth), Same(Eq(lowerBound, nextWidth), Le(k, D(1)))))),
                    "Equality holds exactly at the levels 1 and 2 of W. The bound is the product of c²/(2ab(4a² + c)) and the k-th power of c/(4a² + 2c).",
                    "This is Omega.RatioInterval.QuadraticPowers.le_width_interval."),
                Law("dyadic-rate-iff", "dyadic_rate_iff", "When all widths are at most 2^-k",
                    All(Vars(big, a, b, c), If(setting, And(
                        Same(C("dyadic", W), And(Le(c, twoAb), Le(Pow(c, D(2)), Times(Times(a, b), Plus(four, c))))),
                        If(Le(D(2), big), Same(C("dyadic", W), Le(c, twoAb)))))),
                    "The two inequalities say that the widths at the levels 0 and 1 are at most 1 and 1/2. For D ≥ 2 the first of them implies the second.",
                    "These are Omega.RatioInterval.QuadraticPowers.isDyadic_interval_iff_bounds and isDyadic_interval_iff."),
                Law("least-denominator-in-interval", "least_denominator_in_interval", "The endpoint has the least denominator",
                    All(Vars(big, a, b, k), If(And(Eq(Plus(Pow(a, D(2)), D(1)), Times(big, Pow(b, D(2)))), Lt(D(0), a)),
                        And(All(r, If(C("mem", r, C("W", k)), Le(C("q", k), C("den", r)))), C("mem", Frac(C("p", k), C("q", k)), C("W", k))))),
                    "Here r is any fraction with positive denominator den(r), not necessarily in lowest terms, and mem says that a ratio lies between the endpoints, which are included.",
                    "These are Omega.RatioInterval.QuadraticPowers.denominator_le_of_mem and fraction_mem."))));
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
