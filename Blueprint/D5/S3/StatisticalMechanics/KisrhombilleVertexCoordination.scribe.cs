using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.StatisticalMechanics;

internal sealed class KisrhombilleVertexCoordinationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/StatisticalMechanics/KisrhombilleVertexCoordination";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Distances and coordination at a lattice vertex of the triangular-lattice simplex-inclusion graph.",
        H("Vertex-rooted kisrhombille coordination"),
        Blocks(
            Paragraph(Text("The shared graph has six types of simplex at integer anchors (i,j), namely "
                + "V, H, B, D, U and W in tag order. Distinct simplices are adjacent when one vertex "
                + "support includes the other. In particular, a vertex is adjacent to every containing face.")),
            DescribeStatement("root", "root", "Lattice vertex at the origin",
                Eq(V("root"), Pair(D(0), Pair(D(0), D(0)))), DescribeRole.Definition,
                "The root has tag zero and support consisting of (0,0)."),
            DescribeStatement("distance", "distance", "Graph distance",
                All("s", V("Simplex"), Eq(Call("distance", V("s")),
                    App(Q("SimpleGraph", "dist"), V("graph"), V("root"), V("s")))),
                DescribeRole.Definition, "Distance is the shortest walk from the specified root."),
            DescribeStatement("score", "score", "Affine score", ScoreFormula(), DescribeRole.Definition,
                "The functions alpha, beta and gamma are the three offset coordinates. In tag order "
                + "their triples are (0,0,0), (1,0,1), (0,1,1), (1,1,2), (1,1,1) and (1,1,3)."),
            DescribeStatement("metric", "distance_formula", "Exact distance",
                All("s", V("Simplex"), Eq(Call("distance", V("s")),
                    App(Q("Int", "toNat"), Call("score", V("s"))))),
                DescribeRole.Theorem,
                "Adjacent simplices have scores differing by at most one. A lattice vertex can descend "
                + "through an incident edge to a vertex with score two smaller by moving toward zero in "
                + "one coordinate, or both coordinates when their signs are opposite. Every edge or face "
                + "of positive score has an incident simplex of score one smaller. These steps give a "
                + "walk of length equal to the score, and the adjacency bound proves minimality."),
            DescribeStatement("shell", "a", "Shell cardinality", CountFormula("a", F.Eq),
                DescribeRole.Definition, "Each shell is finite by the bounded coordinate slices."),
            DescribeStatement("ball", "b", "Ball cardinality", CountFormula("b", F.Le),
                DescribeRole.Definition, "A ball includes every simplex at distance at most its radius."),
            DescribeStatement("shell-formula", "shell_formula", "Coordination sequence", ShellFormula(),
                DescribeRole.Theorem,
                "The score inequalities bound i, j and i+j, so each slice is a rectangle with "
                + "two corners cut off. The bound for the defining coordinates proves finiteness, and "
                + "the shared polygon cardinality gives the vertex, horizontal-edge and upward-face "
                + "counts. Reflection gives the other two edge counts and the downward-face count. "
                + "The ball sizes at radii 2k and 2k+1 are 18k²+6k+1 and 18k²+30k+13. Subtracting "
                + "consecutive sizes gives the shell counts stated in OEIS A298036 revision 44, "
                + "Formula, with partial sums in A298037."),
            DescribeStatement("result", "result", "Shell and ball generating functions", ResultFormula(),
                DescribeRole.Theorem,
                "Coefficient comparison gives the two identities over the integers. Each denominator "
                + "factor has constant coefficient one and is a unit in the formal power series ring. "
                + "The shell numerator is from OEIS A298036, Formula. The ball series divides the "
                + "shell series by one minus the formal indeterminate, as in OEIS A298037."))));

    private static DocumentBlock DescribeStatement(string id, string name, string title, Formula formula,
        DescribeRole role, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + name), H(title),
            StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);

    private static Formula ScoreFormula()
    {
        var t = V("t");
        var i = V("i");
        var j = V("j");
        var x = Add(Mul(D(2), i), Call("alpha", t));
        var y = Add(Mul(D(2), j), Call("beta", t));
        var z = Add(Mul(D(2), Parenthesized(Add(i, j))), Call("gamma", t));
        var maximum = Call("max", Call("abs", x), Call("max", Call("abs", y), Call("abs", z)));
        var score = Eq(Call("score", Pair(t, Pair(i, j))), maximum);
        return All("t", Call("Fin", D(6)), All("i", Integers(), All("j", Integers(), score)));
    }

    private static Formula CountFormula(string name, Formula relation) =>
        All("n", Naturals(), Eq(Call(name, V("n")), App(Q("Set", "ncard"),
            Seq(OpenBrace, V("s"), Colon, Sp, V("Simplex"), Sp, Mid, Sp,
                Call("distance", V("s")), Sp, relation, Sp, V("n"), CloseBrace))));

    private static Formula ShellFormula()
    {
        var n = V("n");
        return All("n", Naturals(), Eq(Call("a", n),
            Conditional(Eq(n, D(0)), D(1), Conditional(Eq(new Formula.Modulo(n, D(2)), D(0)),
                Mul(D(6), n), Mul(D(1, 2), n)))));
    }

    private static Formula ResultFormula()
    {
        var x = Q("PowerSeries", "X");
        var typedX = Cast(x, Call("PowerSeries", Integers()));
        var shell = Eq(Mul(Pow(Parenthesized(Sub(D(1), Pow(typedX, D(2)))), D(2)), Series("a")),
            Add(Add(Add(Add(D(1), Mul(D(1, 2), x)), Mul(D(1, 0), Pow(x, D(2)))),
                Mul(D(1, 2), Pow(x, D(3)))), Pow(x, D(4))));
        var ball = Eq(Mul(Parenthesized(Sub(D(1), typedX)), Series("b")), Series("a"));
        return Seq(Parenthesized(shell), Sp, F.Land, Sp, Parenthesized(ball));
    }

    private static Formula Series(string name) => App(Q("PowerSeries", "mk"),
        Seq(LambdaLower, Sp, V("n"), Sp, Mapsto, Sp, Cast(Call(name, V("n")), Integers())));
    private static Formula Conditional(Formula condition, Formula yes, Formula no) =>
        Seq(Operatorname, Grp(V("if")), Sp, Parenthesized(condition), Sp, Operatorname, Grp(V("then")),
            Sp, Parenthesized(yes), Sp, Operatorname, Grp(V("else")), Sp, Parenthesized(no));
    private static Formula Naturals() => Seq(Mathbb, Grp(V("N")));
    private static Formula Integers() => Seq(Mathbb, Grp(V("Z")));
    private static Formula V(string name) => F.Id(name);
    private static Formula App(Formula f, params Formula[] args) => new Formula.Apply(f, [.. args]);
    private static Formula Call(string name, params Formula[] args) => App(Seq(Operatorname, Grp(V(name))), args);
    private static Formula Q(string owner, string name) => Seq(Operatorname, Grp(V(owner), Dot, V(name)));
    private static Formula Parenthesized(Formula f) => Seq(Open, f, Close);
    private static Formula Pair(Formula a, Formula b) => Parenthesized(Seq(a, Comma, Sp, b));
    private static Formula Cast(Formula f, Formula t) => Parenthesized(Seq(f, Colon, Sp, t));
    private static Formula Eq(Formula a, Formula b) => Seq(a, Sp, F.Eq, Sp, b);
    private static Formula Add(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Sub(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula Mul(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);
    private static Formula Pow(Formula a, Formula b) => new Formula.Power(a, b);
    private static Formula All(string name, Formula t, Formula body) =>
        Seq(Forall, Sp, V(name), Colon, Sp, t, Comma, Sp, Parenthesized(body));
}
