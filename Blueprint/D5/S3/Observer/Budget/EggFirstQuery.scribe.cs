using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Budget;

internal sealed class EggFirstQueryDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Observer/Budget/EggFirstQuery.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A total leaf count can conceal an impossible first query. Nine eggs on the "
        + "five-dimensional grid of side six require at least fourteen drops.",
        H("How large can the intact child be?"),
        Blocks(
            Paragraph(Text(
                "In the Cao, Chen and Miller model of PR #8533, side i has N(i) possible "
                + "values numbered from zero. A query q ranges from zero to N(i) on each "
                + "axis. The egg stays intact exactly when x(i) ≥ q(i) for all i. "
                + "A break uses one egg and reveals no coordinate. A strategy may stop early.")),
            Paragraph(Text(
                "Write C(e,h) for the binary leaf capacity with e eggs and h drops. "
                + "It is one if either argument vanishes. Otherwise add the capacities "
                + "C(e−1,h−1) and C(e,h−1). Write U(q) for the box of intact points, "
                + "M for the product of side lengths and V(q) for the product of the "
                + "remaining lengths N(i)−q(i). All differences below are natural subtraction.")),
            Node("leaf-bound", "leaf_bound", "The leaf bound holds on any candidate set", Leaf(),
                "A terminal guess recovers at most one point. At a query, partition S by "
                + "the observed bit and apply induction with the two different egg budgets."),
            Node("upper-box-card", "upperBox_card", "Counting intact points", Box(),
                "Subtract q(i) from every intact coordinate. Adding q(i) gives the inverse "
                + "map. A terminal interval may be empty."),
            Node("first-query", "first_query", "Two bounds on one volume", Split(),
                "The broken child b has e eggs and the intact child a has e+1. Each has "
                + "h drops left. Apply the subset bound to the complement of U(q) and to "
                + "U(q) itself, then use the product formula."),
            Node("large-box", "large_box", "Divisibility at high volume", Large(),
                "Let P be the product of the lengths f(i). With at most one full side "
                + "the product is at most n times (n−1) to the power d−1. Two full sides "
                + "supply the square divisor. Every prime divisor divides some positive factor."),
            Node("cube-six-depth", "cube_six_depth", "Thirteen drops cannot suffice", Depth(),
                "Let G be the side-length function on Fin 5 with G(i) = 6 for every i. The grid has 7776 points. Although "
                + "C(9,13) = 7814, the separate child capacities 3797 and 4017 force "
                + "3979 ≤ V(q) ≤ 4017. Only 3996 is divisible by 36 in that interval, "
                + "and 3996 = 37 × 108. This gives the first-query obstruction of "
                + "Research #361 used in the optimality argument of Research #525."))));

    private static DocumentBlock Node(string id, string name, string title, Formula formula,
        string explanation) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem);

    private static Formula Nats() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Fin(Formula n) => Call("Fin", n);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula All(string x, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(x), domain, body);
    private static Formula Eq(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Le(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Lt(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula Dvd(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.Divides, b);
    private static Formula Sub(Formula a, Formula b) =>
        new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula Imp(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula Both(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Grid(Formula body) =>
        All("d", Nats(), All("N", new Formula.TypeArrow(Fin(F.Id("d")), Nats()), body));
    private static Formula Recover(Formula s, Formula domain) =>
        All("x", domain, Eq(Call("prediction", s, F.Id("x")), F.Id("x")));

    private static Formula Leaf()
    {
        Formula n = F.Id("N"), e = F.Id("e"), h = F.Id("h"), s = F.Id("s"), set = F.Id("S");
        Formula right = Le(Call("card", set), Call("C", e, h));
        Formula law = Imp(Recover(s, set), right);
        return Grid(All("e", Nats(), All("h", Nats(),
            All("s", Call("EggStrategy", n, e, h), All("S", Call("Finset", Call("Point", n)), law)))));
    }

    private static Formula Box()
    {
        Formula i = F.Id("i"), q = F.Id("q");
        var lengths = Sub(Call("N", i), Call("q", i));
        var volume = Seq(Prod, Underscore, Grp(i, Sp, InMacro, Sp, Fin(F.Id("d"))),
            Sp, Open, lengths, Close);
        return Grid(All("q", Call("Query", F.Id("N")), Eq(Call("card", Call("U", q)), volume)));
    }

    private static Formula Split()
    {
        Formula n = F.Id("N"), e = F.Id("e"), h = F.Id("h"), q = F.Id("q");
        Formula next = new Formula.Binary(e, FormulaBinaryOperator.Add, D(1));
        Formula step = Call("drop", q, F.Id("b"), F.Id("a"));
        Formula v = Call("V", q);
        Formula bounds = Both(Le(Sub(F.Id("M"), Call("C", e, h)), v), Le(v, Call("C", next, h)));
        Formula claim = Imp(Call("Correct", step), bounds);
        Formula children = All("b", Call("EggStrategy", n, e, h),
            All("a", Call("EggStrategy", n, next, h), claim));
        return Grid(All("e", Nats(), All("h", Nats(), All("q", Call("Query", n), children))));
    }

    private static Formula Large()
    {
        Formula d = F.Id("d"), n = F.Id("n"), p = F.Id("p"), v = F.Id("P");
        Formula bound = All("i", Fin(d), Le(Call("f", F.Id("i")), n));
        Formula threshold = new Formula.Binary(n, FormulaBinaryOperator.Multiply,
            new Formula.Power(Seq(Open, Sub(n, D(1)), Close), Sub(d, D(1))));
        Formula smooth = All("p", Nats(),
            Imp(Call("Prime", p), Imp(Lt(n, p), new Formula.Not(Dvd(p, v)))));
        Formula result = Both(Dvd(new Formula.Power(n, D(2)), v), smooth);
        Formula claim = Imp(bound, Imp(Lt(threshold, v), result));
        return All("d", Nats(), All("n", Nats(),
            Imp(Lt(D(0), d), All("f", new Formula.TypeArrow(Fin(d), Nats()), claim))));
    }

    private static Formula Depth()
    {
        Formula g = F.Id("G"), t = F.Id("t"), s = F.Id("s");
        return All("t", Nats(), All("s", Call("EggStrategy", g, D(9), t),
            Imp(Recover(s, Call("Point", g)), Le(D(1, 4), t))));
    }
}
