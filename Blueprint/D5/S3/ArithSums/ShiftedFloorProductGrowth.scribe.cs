using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ArithSums;

internal sealed class ShiftedFloorProductGrowthDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/ArithSums/ShiftedFloorProductGrowth.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Logarithmic growth and generating-function radii of shifted floor products.",
        H("Shifted floor products"),
        Blocks(
            Paragraph(Text("The OEIS triangle A207645 supplies the row and column bounds. "
                + "Equation (5) and Corollary 2 of A direct proof and extensions "
                + "of Hanna's floor-product root limit by Ma and Zhang "
                + "supply the logarithmic identity, the limit, and the radii. "
                + "The border sequences are A207646 and A207647. "
                + "The row and antidiagonal sums are A207643 and A207644.")),
            Node("triangle", "Triangle entry", DescribeRole.Definition,
                All("r", All("k", Eqn(Triangle(V("r"), V("k")),
                    RangeOp(Prod, "i", V("k"),
                        Sub(NatDiv(V("r"), Add(V("i"), D(1))), D(1)))))),
                "Natural subtraction and division give the source's factors on the row. "
                + "An empty product is one. A prefix past the boundary contains a zero factor."),
            Node("fullRow", "Right border", DescribeRole.Definition,
                All("r", Eqn(Border(V("r")), Triangle(V("r"), NatDiv(V("r"), D(2))))),
                "The final column is the floor of half the row index."),
            Node("beta", "Logarithmic increments", DescribeRole.Definition,
                All("i", Eqn(Beta(V("i")), Sub(Log(Add(CastReal(V("i")), D(2))),
                    Log(Add(CastReal(V("i")), D(1)))))),
                "The note's weight at j = i + 2 is log(j/(j-1))."),
            Node("d", "Logarithmic growth constant", DescribeRole.Definition,
                Eqn(V("d"), Tsum(Weight())),
                "The denominator j+1 becomes i+3 under the same reindexing."),
            Node("log_identity", "Counting the factors at each threshold", DescribeRole.Theorem,
                LogIdentity(),
                "A factor reaches the source threshold j precisely when its column is at most "
                + "the floor of r/(j+1). The logarithmic increments telescope within each factor."),
            Node("fullRow_growth", "Full-row logarithmic growth", DescribeRole.Theorem,
                And(Call("HasSum", Lam("i", Weight()), V("d")),
                    And(All("r", Seq(Log(CastReal(Border(V("r")))), Sp, Leq, Sp, Mul(CastReal(V("r")), V("d")))),
                        Tendsto("r", Div(Log(CastReal(Border(V("r")))), CastReal(V("r"))), V("d")))),
                "The border includes all thresholds. The Pillai kernel supplies a summable "
                + "majorant, and the Pillai quotient-ratio limit gives convergence at each threshold."),
            Node("rowSum", "Row sum", DescribeRole.Definition,
                All("n", Eqn(Call("rowSum", V("n")),
                    RangeOp(F.Sum, "k", Add(NatDiv(V("n"), D(2)), D(1)), Triangle(V("n"), V("k"))))),
                "Every column through the right border is included."),
            Node("antidiagonalSum", "Antidiagonal sum", DescribeRole.Definition,
                All("n", Eqn(Call("antidiagonalSum", V("n")),
                    RangeOp(F.Sum, "k", Add(NatDiv(V("n"), D(2)), D(1)),
                        Triangle(Sub(Add(V("n"), D(1)), V("k")), V("k"))))),
                "The row and column add to n+1. The summation includes the source's zero terms."),
            Node("generating_function_radii", "Generating-function radii", DescribeRole.Theorem,
                And(Radius("rowSum", V("d")), Radius("antidiagonalSum", Mul(Div(D(3), D(4)), V("d")))),
                "The full row supplies a lower bound for the row sum. On an antidiagonal, "
                + "column floor((n+2)/4) already contains all nontrivial factors of its row. "
                + "Each nonzero entry is bounded by exp(3(n+1)d/4). "
                + "The Cauchy–Hadamard theorem gives both radii."),
            Node("border_root_limits", "Even and odd border roots", DescribeRole.Theorem,
                And(BorderLimit(Mul(D(2), V("n"))), BorderLimit(Add(Mul(D(2), V("n")), D(1)))),
                "The row index divided by the root index tends to two in both subsequences."))));

    private static DocumentBlock Node(string name, string title, DescribeRole role, Formula formula, string prose) =>
        Describe.Lean(DescribeId.Create("shifted-floor-" + name.ToLowerInvariant().Replace("_", "-")),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.FromAuthor(Disp(formula)),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), role);

    private static Formula LogIdentity()
    {
        var r = V("r");
        var k = V("k");
        var i = V("i");
        var count = Call("min", k, NatDiv(r, Add(i, D(3))));
        var formula = Eqn(Log(CastReal(Triangle(r, k))), Tsum(Mul(CastReal(count), Beta(i))));
        return All("r", All("k", Seq(k, Sp, Leq, Sp, NatDiv(r, D(2)), Sp, Implies, Sp, formula)));
    }

    private static Formula BorderLimit(Formula r) =>
        Tendsto("n", new Formula.Power(CastReal(Border(r)), Div(D(1), CastReal(V("n")))),
            Call("exp", Mul(D(2), V("d"))));

    private static Formula Radius(string coefficient, Formula logGrowth) =>
        Eqn(Call("radius", Call("ofScalars", Reals(), Lam("n", CastReal(Call(coefficient, V("n")))))),
            Call("ofReal", Call("exp", Seq(Minus, Parens(logGrowth)))));

    private static Formula Weight() => Div(Beta(V("i")), Add(CastReal(V("i")), D(3)));
    private static Formula Triangle(Formula r, Formula k) => Call("triangle", r, k);
    private static Formula Border(Formula r) => Call("fullRow", r);
    private static Formula Beta(Formula i) => Call("beta", i);
    private static Formula Log(Formula x) => Call("log", x);
    private static Formula NatDiv(Formula x, Formula y) => Call("div", x, y);
    private static Formula Tendsto(string n, Formula f, Formula limit) =>
        Call("Tendsto", Lam(n, f), V("atTop"), Call("nhds", limit));
    private static Formula Tsum(Formula f) => Call("tsum", Lam("i", f));
    private static Formula V(string name) => F.Id(name);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(V(name))), [.. args]);
    private static Formula Parens(Formula x) => Seq(Open, x, Close);
    private static Formula Naturals() => Seq(Mathbb, Grp(V("N")));
    private static Formula Reals() => Seq(Mathbb, Grp(V("R")));
    private static Formula CastReal(Formula value) => Parens(Seq(value, Colon, Sp, Reals()));
    private static Formula Eqn(Formula x, Formula y) => Seq(x, Sp, Eq, Sp, y);
    private static Formula And(Formula x, Formula y) => Seq(Parens(x), Sp, Land, Sp, Parens(y));
    private static Formula Add(Formula x, Formula y) => new Formula.Binary(x, FormulaBinaryOperator.Add, y);
    private static Formula Sub(Formula x, Formula y) => new Formula.Binary(x, FormulaBinaryOperator.Subtract, y);
    private static Formula Mul(Formula x, Formula y) => new Formula.Binary(x, FormulaBinaryOperator.Multiply, y);
    private static Formula Div(Formula x, Formula y) => new Formula.Fraction(x, y);
    private static Formula All(string n, Formula body) =>
        Seq(Forall, Sp, V(n), Sp, InMacro, Sp, Naturals(), Comma, Sp, body);
    private static Formula Lam(string n, Formula body) =>
        Parens(Seq(V("fun"), Sp, Parens(Seq(V(n), Colon, Sp, Naturals())), Sp, Mapsto, Sp, body));
    private static Formula RangeOp(Formula op, string n, Formula end, Formula body) =>
        Seq(new Formula.Subscript(op, Seq(V(n), Sp, InMacro, Sp, Call("range", end))), Sp, Parens(body));
}
