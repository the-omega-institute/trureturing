using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.BalancedDoubleStars;

internal sealed class AffinePaletteDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/BalancedDoubleStars/AffinePalette.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/khamsehsafareh2026doublestars");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two affine slopes per color give counterexamples to the double-star formula for every palette of at least four colors.",
        H("Affine palette counterexamples for double stars"),
        Blocks(
            Node("affine-palette-ordinary-copy", "HasCopy", "Ordinary color-omitting copy",
                HasCopyDefinition(),
                "For a graph G on U and an edge labeling chi of the complete graph on V, "
                + "an ordinary copy is a vertex injection that takes every edge of G into the "
                + "complement of the graph of one common omitted color. Extra host edges are allowed.",
                DescribeRole.Definition),
            Node("affine-palette-common-neighbor-check", "commonNeighborCheck",
                "Common neighbors in the omitted color",
                CommonNeighborDefinition(),
                "For each color c and each pair joined by an edge avoiding c, "
                + "the check requires a vertex joined to both endpoints in color c.",
                DescribeRole.Definition),
            Node("affine-palette-exists-labeling", "exists_affine_labeling",
                "The affine coloring",
                All("p", Naturals, All("t", Naturals,
                    Imp(Call("Prime", P), Imp(LeOf(D(1), T), Imp(PaletteFits,
                        Exists("chi", Colorings(Order), Check)))))),
                "Use the points of the affine plane over the field of p elements. Assign slopes "
                + "2c and 2c+1 to color c and assign the remaining slopes and the vertical direction "
                + "to color zero. The assigned slopes are distinct residues. For an edge avoiding "
                + "c, intersect the line of slope 2c through its first endpoint with the line of "
                + "slope 2c+1 through its second endpoint. The two distinct slopes give a unique "
                + "intersection. Equality with either endpoint would give color c to the original "
                + "edge, so this intersection supplies the required common neighbor.",
                DescribeRole.Theorem),
            Node("affine-palette-counterexample", "Counterexample", "Comparison at the spanning order",
                CounterexampleDefinition(),
                "Here a is the floor of (p squared minus 3) divided by 2, using natural subtraction, "
                + "and b is a+1. The graph D(a,b) has adjacent centers with a leaves at the first "
                + "and b at the second. Forces(t,G,n) means every t-coloring of the complete graph "
                + "on n vertices has an ordinary copy of G omitting a color. Every embedding of "
                + "D(a,b) at the stated order is surjective. The common neighbor in the omitted "
                + "color can be neither center nor a leaf, contradicting surjectivity. This is "
                + "the obstruction in condition (C4) of the published embedding criterion at zero slack. "
                + "At any vertex, the least color degree is at most a by averaging, leaving at least "
                + "b+1 neighbors available for the star. Restriction preserves avoidance on smaller "
                + "complete hosts. [Lemma 2.2(C4)](https://arxiv.org/html/2612.18292v1#S2.Thmtheorem2) · "
                + "[Lemma 2.1](https://arxiv.org/html/2612.18292v1#S2.Thmtheorem1)",
                DescribeRole.Definition),
            Node("affine-palette-problem-9-2", "result",
                "Counterexamples for every palette of at least four colors",
                All("t", Naturals, Imp(LeOf(D(4), T), And(
                    All("p", Naturals, Imp(Call("Prime", P), Imp(Call("Odd", P),
                        Imp(PaletteFits, Counterexample)))),
                    All("M", Naturals, Exists("p", Naturals, And(LeOf(I("M"), P),
                        And(Call("Prime", P), And(Call("Odd", P),
                            And(PaletteFits, Counterexample))))))))),
                "The least forcing order for the star exists and is at most p squared. "
                + "The double star has p squared vertices and every forcing order for it "
                + "is strictly greater than p squared. Thus the proposed equality in Question "
                + "1.2 fails for each t at least four, answering that clause of Problem 9.2. "
                + "The unboundedness of the primes gives unbounded eligible p and hence "
                + "infinitely many distinct leaf pairs for each such t. "
                + "[Question 1.2](https://arxiv.org/html/2612.18292v1#S1.Thmtheorem2) · "
                + "[Problem 9.2](https://arxiv.org/html/2612.18292v1#S9.Thmtheorem2)",
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("khamseh-safareh-2026-problem-9-2-affine-palette"),
                    ResolutionKind.Refuted)))));

    private static Formula HasCopyDefinition()
    {
        var u = I("U");
        var v = I("V");
        var graph = I("G");
        var type = Seq(Operatorname, Grp(I("Type")));
        var copy = Exists("c", Call("Fin", T), Exists("f", Call("Embedding", u, v),
            LeOf(Call("map", graph, I("f")), Call("complement", ColorGraph))));
        var labeling = Call("TopEdgeLabeling", v, Call("Fin", T));
        var definition = IffOf(Call("HasCopy", graph, Chi), copy);
        return All("U", type, All("V", type, All("t", Naturals,
            All("G", Call("SimpleGraph", u), All("chi", labeling, definition)))));
    }

    private static Formula CommonNeighborDefinition()
    {
        var order = I("N");
        var vertices = Call("Fin", order);
        var neighbors = All("c", Call("Fin", T), All("x", vertices, All("y", vertices,
            Imp(Adj(Call("complement", ColorGraph), "x", "y"),
                Exists("w", vertices, And(Adj(ColorGraph, "x", "w"), Adj(ColorGraph, "y", "w")))))));
        return All("t", Naturals, All("N", Naturals, All("chi", Colorings(order),
            IffOf(Check, neighbors))));
    }

    private static Formula CounterexampleDefinition()
    {
        var a = new Formula.Floor(new Formula.Fraction(
            Call("max", Seq(Order, Minus, D(3)), D(0)), D(2)));
        var b = Seq(I("a"), Plus, D(1));
        var clauses = Seq(Open, Let("a", a), Quad, Let("b", b), Quad,
            Seq(Operatorname, Grp(I("in"))), Sp, CounterexampleClauses(), Close);
        return All("t", Naturals, All("p", Naturals, IffOf(Counterexample, clauses)));
    }

    private static Formula Let(string name, Formula value) =>
        Seq(Operatorname, Grp(I("let")), Sp, I(name), Sp, Colon, Eq, Sp, value);

    private static Formula CounterexampleClauses()
    {
        var a = I("a");
        var b = I("b");
        var r = I("r");
        var n = I("n");
        var doubleStar = Call("D", a, b);
        var star = Call("Star", Seq(b, Plus, D(1)));
        var vertexCount = Seq(a, Plus, b, Plus, D(2));
        var avoiding = Exists("chi", Colorings(Order), new Formula.Not(Call("HasCopy", doubleStar, Chi)));
        var least = And(Forces(star, r),
            All("m", Naturals, Imp(Forces(star, I("m")), LeOf(r, I("m")))));
        return And(LeOf(D(1), a), And(LeOf(a, b), And(EqOf(vertexCount, Order),
            And(avoiding, And(Forces(star, Order),
                Exists("r", Naturals, And(least, All("n", Naturals,
                    Imp(Forces(doubleStar, n), LtOf(Call("max", r, vertexCount), n))))))))));
    }

    private static Formula T => I("t");
    private static Formula P => I("p");
    private static Formula Chi => I("chi");
    private static Formula Naturals => Seq(Mathbb, Grp(I("N")));
    private static Formula Order => new Formula.Power(P, D(2));
    private static Formula PaletteFits => LeOf(Seq(D(2), T), P);
    private static Formula ColorGraph => Call("colorGraph", Chi, I("c"));
    private static Formula Check => EqOf(Call("commonNeighborCheck", Chi), Seq(Operatorname, Grp(I("true"))));
    private static Formula Counterexample => Call("Counterexample", T, P);
    private static Formula Forces(Formula graph, Formula order) => Call("Forces", T, graph, order);
    private static Formula Colorings(Formula order) => Call("TopEdgeLabeling", Call("Fin", order), Call("Fin", T));
    private static Formula Adj(Formula graph, string x, string y) => Call("Adj", graph, I(x), I(y));
    private static Formula I(string name) => F.Id(name);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(I(name))), [.. args]);
    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);
    private static Formula Exists(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), domain, body);
    private static Formula EqOf(Formula a, Formula b) => Seq(a, Sp, Eq, Sp, b);
    private static Formula IffOf(Formula a, Formula b) => Seq(a, Sp, Iff, Sp, b);
    private static Formula LeOf(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula LtOf(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula And(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Imp(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.Implies, b);

    private static DocumentBlock Node(string id, string declaration, string title,
        Formula formula, string prose, DescribeRole role, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role, resolution);
}
