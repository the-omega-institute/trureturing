using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.GeneralPosition;

internal sealed class CodyDetoreQuestion67RefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/Combinatorics/Graph/GeneralPosition/CodyDetoreQuestion67Refutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphInvariants/codydetore2026metricperfection");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A 17-vertex tree has bounded-geodesic clique number nine and chromatic number four at (4, 8).",
        H("A tree that fails metric perfection"),
        Blocks(
            Node("geodesic", "Bounded geodesics", "Geodesic", GeodesicFormula(),
                "A bounded geodesic is a native graph walk whose length equals the distance between "
                    + "its endpoints and is at most d. A walk attaining the distance is a path. An endpoint "
                    + "pair with no walk cannot supply a geodesic.", DescribeRole.Definition),
            Node("metric-clique", "Bounded-geodesic cliques", "MetricClique", CliqueFormula(),
                "Each k-element subset of S must lie on the support of one bounded geodesic. Its "
                    + "endpoints and the geodesic may vary with the subset.", DescribeRole.Definition),
            Node("proper-coloring", "Proper colorings for bounded geodesics", "Proper", ProperFormula(),
                "On every bounded geodesic each color appears on strictly fewer than k distinct vertices. "
                    + "The support is converted to a finite set before counting. Fin c labels the c colors.",
                DescribeRole.Definition),
            Node("color-counts", "Admissible positive color counts", "HasColoring", ColoringsFormula(),
                "A positive count c is admissible when a proper coloring into Fin c exists. The "
                    + "least admissible count is the chromatic number in Definition 1.1.",
                DescribeRole.Definition),
            Node("clique-sizes", "Attainable clique cardinalities", "CliqueSize", SizesFormula(),
                "The set contains the cardinalities of all finite cliques. Its greatest element "
                    + "is the clique number on a finite graph.", DescribeRole.Definition),
            Node("claim", "The universal assertion of Question 6.7", "claim", ClaimFormula(),
                "Question 6.7, arXiv:2601.04351v2, page 21. “Are all finite trees k, d-perfect "
                    + "for all positive integers k, d?” "
                    + "Definition 3.1, page 8, uses positive d and 2 ≤ k ≤ d + 1. The embedding e presents "
                    + "any nonempty induced subgraph H of T up to relabeling by preserving and reflecting "
                    + "adjacency. The premise Nonempty(W) requires H to have a vertex. All distances "
                    + "in the extrema are taken in H. Since k ≥ 2, the natural "
                    + "quotient NatDiv(w + (k - 2), k - 1) is the ceiling of w divided by k - 1.",
                DescribeRole.Definition),
            Node("result", "A 17-vertex counterexample", "result", new Formula.Not(Paren(PerfectionFormula())),
                "Four paths of four edges share one endpoint. The parent edges give a simple graph "
                    + "on 17 vertices with 16 edges. An edge bound and a strict descent toward each target "
                    + "certify the native distances and connectedness, so the graph is a tree. Every "
                    + "geodesic meets at most two arms. Any set of ten or more vertices contains vertices "
                    + "from three arms, and a fourth vertex extends those three to a four-subset that no "
                    + "geodesic contains. Two complete arms and the hub lie on a length-eight geodesic "
                    + "and form a clique of size nine. In a three-coloring some color repeats within each "
                    + "four-vertex arm. Two of the four repeated colors agree, and the geodesic joining "
                    + "those arms' leaves contains the four same-colored vertices. Any coloring with fewer "
                    + "colors could be relabeled into three colors. Coloring by depth modulo four works "
                    + "because a geodesic is contained in two arms and their hub. The chromatic number is "
                    + "therefore four. The identity embedding takes the entire tree as its own induced "
                    + "subgraph, and the hub supplies a vertex. The assertion would give four equal "
                    + "to the ceiling of nine divided by three.",
                DescribeRole.Theorem, fromRepo: true, resolution: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("cody-detore-2026-question-6-7-refutation"),
                    ResolutionKind.Refuted))),
        []));

    private static DocumentBlock Node(string id, string title, string declaration,
        Formula formula, string prose, DescribeRole role, bool fromRepo = false,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.FromAuthor(Disp(formula)),
            fromRepo ? AssessedProvenance.FromRepo(Source) : AssessedProvenance.FromLiterature(Source),
            Blocks(Paragraph(Text(prose))), role, resolution);

    private static Formula GeodesicFormula()
    {
        var graph = F.Id("G");
        var vert = F.Id("V");
        var a = F.Id("a");
        var b = F.Id("b");
        var walk = F.Id("p");
        var d = F.Id("d");
        return GraphParameters(All("a", vert, All("b", vert,
            All("p", Call("Walk", graph, a, b), All("d", Nat(),
                IffOf(Call("Geodesic", walk, d), And(
                    EqOf(Call("length", walk), Call("dist", graph, a, b)),
                    LeOf(Call("length", walk), d))))))));
    }

    private static Formula CliqueFormula()
    {
        var graph = F.Id("G");
        var vert = F.Id("V");
        var k = F.Id("k");
        var d = F.Id("d");
        var s = F.Id("S");
        var u = F.Id("U");
        var a = F.Id("a");
        var b = F.Id("b");
        var walk = F.Id("p");
        var x = F.Id("x");
        var contains = Some("a", vert, Some("b", vert, Some("p", Call("Walk", graph, a, b),
            And(Call("Geodesic", walk, d),
                All("x", vert, Imp(Member(x, u), Member(x, Call("support", walk))))))));
        var subsets = All("U", Call("Finset", vert), Imp(
            Rel(u, FormulaRelationOperator.SubsetOf, s),
            Imp(EqOf(Call("card", u), k), contains)));
        return GraphParameters(All("k", Nat(), All("d", Nat(), All("S", Call("Finset", vert),
            IffOf(Call("MetricClique", graph, k, d, s), subsets)))));
    }

    private static Formula ProperFormula()
    {
        var graph = F.Id("G");
        var vert = F.Id("V");
        var k = F.Id("k");
        var d = F.Id("d");
        var c = F.Id("c");
        var f = F.Id("f");
        var a = F.Id("a");
        var b = F.Id("b");
        var walk = F.Id("p");
        var j = F.Id("j");
        var x = F.Id("x");
        var count = Call("card", Call("filter",
            Paren(Seq(LambdaLower, Sp, Typed(x, vert), Sp, Mapsto, Sp,
                EqOf(Call("f", x), j))),
            Call("toFinset", Call("support", walk))));
        var onWalks = All("a", vert, All("b", vert, All("p", Call("Walk", graph, a, b),
            Imp(Call("Geodesic", walk, d), All("j", Call("Fin", c),
                Rel(count, FormulaRelationOperator.LessThan, k))))));
        return GraphParameters(All("k", Nat(), All("d", Nat(), All("c", Nat(),
            All("f", ColorFunction(vert, c),
                IffOf(Call("Proper", graph, k, d, f), onWalks))))), decidable: true);
    }

    private static Formula ColoringsFormula()
    {
        var graph = F.Id("G");
        var vert = F.Id("V");
        var k = F.Id("k");
        var d = F.Id("d");
        var c = F.Id("c");
        var f = F.Id("f");
        return GraphParameters(All("k", Nat(), All("d", Nat(), All("c", Nat(),
            IffOf(Call("HasColoring", graph, k, d, c),
                And(Rel(D(0), FormulaRelationOperator.LessThan, c),
                    Some("f", ColorFunction(vert, c), Call("Proper", graph, k, d, f))))))),
            decidable: true);
    }

    private static Formula SizesFormula()
    {
        var graph = F.Id("G");
        var vert = F.Id("V");
        var k = F.Id("k");
        var d = F.Id("d");
        var n = F.Id("n");
        var s = F.Id("S");
        var sizes = SetOf("n", Some("S", Call("Finset", vert),
            And(Call("MetricClique", graph, k, d, s), EqOf(Call("card", s), n))));
        return GraphParameters(All("k", Nat(), All("d", Nat(),
            EqOf(Call("CliqueSize", graph, k, d), sizes))));
    }

    private static Formula ClaimFormula() => IffOf(F.Id("claim"), PerfectionFormula());

    private static Formula PerfectionFormula()
    {
        var vert = F.Id("V");
        var sub = F.Id("W");
        var tree = F.Id("T");
        var graph = F.Id("H");
        var e = F.Id("e");
        var a = F.Id("a");
        var b = F.Id("b");
        var k = F.Id("k");
        var d = F.Id("d");
        var w = F.Id("w");
        var x = F.Id("x");
        var induced = All("a", sub, All("b", sub, IffOf(Call("Adj", graph, a, b),
            Call("Adj", tree, new Formula.Apply(e, [a]), new Formula.Apply(e, [b])))));
        var colors = SetOf("c", Call("HasColoring", graph, k, d, F.Id("c")));
        var bound = Call("NatDiv", Add(w, Paren(Sub(k, D(2)))), Sub(k, D(1)));
        var extrema = Some("w", Nat(), Some("x", Nat(),
            And(Call("IsGreatest", Call("CliqueSize", graph, k, d), w),
                And(Call("IsLeast", colors, x), EqOf(x, bound)))));
        var parameters = All("k", Nat(), All("d", Nat(),
            Imp(LeOf(D(1), d), Imp(LeOf(D(2), k), Imp(LeOf(k, Add(d, D(1))), extrema)))));
        var graphs = All("T", Call("SimpleGraph", vert), All("H", Call("SimpleGraph", sub),
            All("e", Call("Embedding", sub, vert),
                Imp(Call("IsTree", tree), Imp(induced, parameters)))));
        return All("V", TypeOf(), All("W", TypeOf(),
            Instance(Call("Finite", vert), Instance(Call("Finite", sub),
                Instance(Call("Nonempty", sub), Instance(Call("DecidableEq", sub), graphs))))));
    }

    private static Formula GraphParameters(Formula body, bool decidable = false)
    {
        var vert = F.Id("V");
        var graph = All("G", Call("SimpleGraph", vert), body);
        return All("V", TypeOf(), decidable ? Instance(Call("DecidableEq", vert), graph) : graph);
    }

    private static Formula TypeOf() => new Formula.NamedConstant(FormulaIdentifier.Create("Type"));
    private static Formula Nat() => new Formula.NamedConstant(FormulaIdentifier.Create("Nat"));
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);
    private static Formula Some(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), domain, body);
    private static Formula Instance(Formula instance, Formula body) =>
        Seq(OpenBracket, instance, CloseBracket, Comma, Sp, body);
    private static Formula SetOf(string name, Formula body) =>
        Seq(OpenBrace, Typed(F.Id(name), Nat()), Sp, Mid, Sp, body, CloseBrace);
    private static Formula Paren(Formula body) => Seq(Open, body, Close);
    private static Formula Typed(Formula name, Formula type) => Seq(name, Sp, Colon, Sp, type);
    private static Formula ColorFunction(Formula vert, Formula c) => new Formula.TypeArrow(vert, Call("Fin", c));
    private static Formula Rel(Formula a, FormulaRelationOperator op, Formula b) => new Formula.Relation(a, op, b);
    private static Formula EqOf(Formula a, Formula b) => Rel(a, FormulaRelationOperator.Equal, b);
    private static Formula LeOf(Formula a, Formula b) => Rel(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Member(Formula a, Formula b) => Rel(a, FormulaRelationOperator.MemberOf, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(Paren(a), FormulaLogicOperator.And, Paren(b));
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(Paren(a), FormulaLogicOperator.Implies, Paren(b));
    private static Formula IffOf(Formula a, Formula b) => new Formula.Logic(Paren(a), FormulaLogicOperator.Iff, Paren(b));
    private static Formula Add(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Sub(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
}
