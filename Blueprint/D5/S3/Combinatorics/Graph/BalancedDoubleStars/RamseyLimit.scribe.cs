using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.BalancedDoubleStars;

internal sealed class RamseyLimitDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/BalancedDoubleStars/RamseyLimit";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/khamsehsafareh2026doublestars");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The normalized three-color Ramsey numbers of balanced double stars omitting a color converge.",
        H("The balanced double-star Ramsey limit"),
        Blocks(
            Node("availableLeaves", "Available leaves",
                "In a finite simple graph, take the neighbor set of the first center and erase the "
                + "opposite center. Looplessness already excludes the first center. "
                + "Fintype enumerates the vertices, decidable adjacency selects the neighbors, "
                + "and decidable vertex equality lets us erase the opposite center.",
                DescribeRole.Definition),
            Node("hasCopy_iff_leaf_counts", "The leaf criterion for any host order",
                "For an eligible center edge the two available leaf sets must each have at least a "
                + "vertices, and their union must have at least 2a. To choose the first a leaves, use "
                + "as many vertices outside the second set as possible. The union bound then leaves "
                + "at least a choices for the second set. Inject the centers and the two disjoint "
                + "leaf sets into the host to obtain an ordinary copy. In a three-colored complete host "
                + "with a positive balanced leaf count a and n at least 2a+2, these are the conditions "
                + "of Khamseh–Safareh, Lemma 2.2, expressed using available leaves. Here the host order "
                + "and leaf count are arbitrary natural numbers."),
            Node("ramsey", "The Ramsey threshold",
                "R(a) is the least complete host order at which every three-coloring contains an "
                + "ordinary D(a,a) with a common omitted color on the center and pendant edges.",
                DescribeRole.Definition),
            Node("ramsey_le_linear", "Finiteness via a dense complement",
                "At order 3a+2 each host edge belongs to two of the three omitted-color graphs. "
                + "One therefore has more than a times the host order in edges. Delete vertices of "
                + "current degree at most a, retaining this strict inequality with the current "
                + "order. The remaining graph has minimum degree at least a+1 and some vertex of "
                + "degree at least 2a+1. That vertex and any neighbor pass the leaf criterion. "
                + "Khamseh–Safareh, Corollary 3.2, gives this bound for at least three colors and "
                + "positive a. The three-color pruning proof also covers a = 0."),
            Node("ramsey_le_iff_forces", "The forcing orders",
                "Restriction to the first R(a) vertices transports a copy back to every larger "
                + "complete host. Leastness gives the converse."),
            Node("spanning_order_le_ramsey", "The spanning lower bound",
                "The tree has 2a+2 distinct vertices, so its vertex set cannot embed into a host "
                + "of order 2a+1."),
            Node("ramsey_mono", "Monotonicity in the leaf count",
                "A copy with more leaves on both sides supplies the required copy by trimming "
                + "each side to the smaller leaf count."),
            Node("ramsey_clone", "Full-clone inequality",
                "Take a coloring avoiding the tree at order R(a)-1. In an omitted-color graph, "
                + "all neighbors of a vertex of degree at least 2a+1 have degree at most a. "
                + "If a high vertex exists, the host has at least 2a+2 vertices, so the low-degree "
                + "sets of distinct colors are disjoint. Two colors with high vertices would "
                + "require at least 4a+2 low vertices, exceeding the host order. Use the unique "
                + "high-degree color, if present, for edges within each clone class. The original "
                + "colors determine all other edges. A pair in one class either uses the omitted "
                + "color on its center edge or has too few leaves in its union. For distinct "
                + "classes, a failed base leaf count remains too small after multiplying by q "
                + "and adding the available vertices in the two center classes."),
            Node("ramsey_ratio_tendsto", "Convergence to the shifted supremum",
                "For natural m at least two, set A(m) = R(m-1)-1 using natural subtraction. "
                + "The ratios are real, with subtraction performed before coercion. "
                + "The clone inequality gives A(qm) at least q A(m), and monotonicity allows q to be the quotient of n by m. "
                + "For fixed m the remainder contributes a vanishing relative error to the lower "
                + "bound on A(n)/n. The supremum bounds every term above, while any strict lower "
                + "test value lies below some A(m)/m and hence eventually below A(n)/n. The shift "
                + "and the two unit corrections preserve the limit for R(a)/a.",
                resolution: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("khamseh-safareh-2026-problem-9-2-limit-existence"),
                    ResolutionKind.Proved))),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Combinatorics/Graph/BalancedDoubleStars/BlowupLowerBound"))
        ]));

    private static DocumentBlock Node(string declaration, string title, string prose,
        DescribeRole role = DescribeRole.Theorem, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create("balanced-double-star-" + declaration.Replace('_', '-').ToLowerInvariant()), DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.FromAuthor(Disp(Statement(declaration))), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role, resolution);

    private static Formula Statement(string declaration)
    {
        var a = F.Id("a");
        var n = F.Id("n");
        var m = F.Id("m");
        var q = F.Id("q");
        var c = F.Id("c");
        var x = F.Id("x");
        var y = F.Id("y");
        var chi = F.Id("chi");
        var g = F.Id("G");
        var v = F.Id("V");
        var availableLeavesEquation = Equal(
            Ascribed(Named("availableLeaves", g, x, y), Named("Finset", v)),
            Named("erase", Named("neighborFinset", g, x), y));
        var leavesForGraph = All("G", Named("SimpleGraph", v),
            Instance(Named("DecidableRel", Named("Adj", g)),
                All("x", v, All("y", v, availableLeavesEquation))));
        var left = Named("availableLeaves", OmissionGraph(chi, c), x, y);
        var right = Named("availableLeaves", OmissionGraph(chi, c), y, x);
        var requiredLeaves = And(AtMost(a, Named("card", left)), And(
            AtMost(a, Named("card", right)),
            AtMost(Times(Num(2), a), Named("card", Seq(left, Sp, Cup, Sp, right)))));
        var eligiblePair = Some("c", Named("Fin", Num(3)), Some("x", Named("Fin", n),
            Some("y", Named("Fin", n), And(Named("Adj", OmissionGraph(chi, c), x, y), requiredLeaves))));
        var shiftedNumerator = Ascribed(Sub(R(Ascribed(Sub(m, Num(1)), Naturals)), Num(1)), Naturals);
        var shiftedRatio = RealRatio(shiftedNumerator, m);
        var limit = Named("sup", Seq(OpenBrace, shiftedRatio, Sp, Mid, Sp,
            m, Sp, InMacro, Sp, Naturals, Comma, Sp, AtMost(Num(2), m), CloseBrace));

        return declaration switch
        {
            "availableLeaves" => All("V", F.Id("Type"), Instance(Named("Fintype", v),
                Instance(Named("DecidableEq", v), leavesForGraph))),
            "hasCopy_iff_leaf_counts" => All("a", Naturals, All("n", Naturals,
                All("chi", Colorings(n), IffFormula(Named("HasCopy", a, chi), eligiblePair)))),
            "ramsey" => All("a", Naturals,
                Equal(R(a), Named("min", Seq(OpenBrace, n, Sp, Mid, Sp, Forces(a, n), CloseBrace)))),
            "ramsey_le_linear" => All("a", Naturals, AtMost(R(a), Add(Times(Num(3), a), Num(2)))),
            "ramsey_le_iff_forces" => All("a", Naturals, All("n", Naturals,
                IffFormula(AtMost(R(a), n), Forces(a, n)))),
            "spanning_order_le_ramsey" => All("a", Naturals,
                AtMost(Add(Times(Num(2), a), Num(2)), R(a))),
            "ramsey_mono" => Named("Monotone", F.Id("R")),
            "ramsey_clone" => All("a", Naturals, All("q", Naturals,
                new Formula.Logic(new Formula.Relation(Num(0), FormulaRelationOperator.LessThan, q),
                    FormulaLogicOperator.Implies,
                    AtMost(Add(Times(q, Sub(R(a), Num(1))), Num(1)),
                        R(Sub(Times(q, Add(a, Num(1))), Num(1))))))),
            "ramsey_ratio_tendsto" => Named("Tendsto",
                Seq(Open, LambdaLower, Sp, a, Colon, Sp, Naturals, Sp, Mapsto, Sp,
                    RealRatio(R(a), a), Close), F.Id("atTop"), Named("nhds", limit)),
            _ => throw new System.ArgumentOutOfRangeException(nameof(declaration))
        };
    }

    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Reals => Seq(Mathbb, Grp(F.Id("R")));
    private static Formula Ascribed(Formula value, Formula type) =>
        Seq(Open, value, Sp, Colon, Sp, type, Close);
    private static Formula RealRatio(Formula numerator, Formula denominator) =>
        new Formula.Fraction(Ascribed(numerator, Reals), Ascribed(denominator, Reals));
    private static Formula R(Formula a) => new Formula.Apply(F.Id("R"), [a]);
    private static Formula Named(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
    private static Formula OmissionGraph(Formula chi, Formula c) =>
        Named("complement", Named("labelGraph", chi, c));
    private static Formula Colorings(Formula n) =>
        Named("TopEdgeLabeling", Named("Fin", n), Named("Fin", Num(3)));
    private static Formula Forces(Formula a, Formula n) =>
        All("chi", Colorings(n), Named("HasCopy", a, F.Id("chi")));
    private static Formula All(string x, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(x), type, body);
    private static Formula Instance(Formula type, Formula body) =>
        Seq(OpenBracket, type, CloseBracket, Comma, Sp, body);
    private static Formula Some(string x, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(x), type, body);
    private static Formula AtMost(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula IffFormula(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.Iff, b);
    private static Formula And(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Add(Formula a, Formula b) =>
        new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Sub(Formula a, Formula b) =>
        new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula Times(Formula a, Formula b) =>
        new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);

}
