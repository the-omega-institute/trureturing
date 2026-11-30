using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.GeneralPosition;

internal sealed class CodyDetoreQuestion66Document : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/Combinatorics/Graph/GeneralPosition/CodyDetoreQuestion66.";
    private static readonly LibraryNoteRef Paper =
        LibraryNoteRef.Create("D5/L/GraphInvariants/codydetore2026metricperfection");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The (3,2)-perfect graphs are exactly the graphs admitting a two-coloring "
            + "whose monochromatic connected components are cliques.",
        H("Metric perfection and two subcolors"),
        Blocks(
            Node("perfection-equality", "Equality on one graph", "PerfectionEquality",
                GraphParameters(All("b", Constant("Bool"), PerfectionDefinition())),
                "Vertices form a type V in any universe. The clique sizes are the cardinalities "
                    + "of finite sets whose every three-element subset lies on a shortest path "
                    + "of length at most two. A clique in the set-based sense has at most four "
                    + "vertices, so this gives the same greatest cardinality on any vertex type. "
                    + "The admissible palettes are the positive counts of Definition 1.1, with "
                    + "zero also admitted exactly when b is true and V is empty. A positive "
                    + "palette has fewer than three vertices of any one color on each bounded "
                    + "geodesic. Natural division of omega plus one by two is the ceiling "
                    + "of omega divided by two.",
                DescribeRole.Definition),
            Node("cluster-bicolorable", "Two subcolors", "ClusterBicolorable",
                GraphParameters(IffOf(Call("ClusterBicolorable", F.Id("G")), ClusterDefinition())),
                "Fin 2 supplies two labels, either of which can be unused. For a label i, "
                    + "the graph induced on its color class has its own connected components. "
                    + "Every pair of distinct vertices in the support of each component is adjacent.",
                DescribeRole.Definition),
            Node("result", "Classification of (3,2)-perfect graphs", "result",
                GraphParameters(ResultFormula()),
                "Question 6.6 of arXiv:2601.04351v2 asks which graphs are (3,2)-perfect. "
                    + "Definition 3.1 tests the equality in every induced graph, with all distances "
                    + "computed in that induced graph. A three-vertex set on a geodesic of length "
                    + "at most two induces a path. In a (3,2)-clique on five vertices, a nonedge "
                    + "would force each of the other three vertices to be adjacent to both ends "
                    + "of the nonedge. Those three vertices would have to be pairwise nonadjacent, "
                    + "contradicting the requirement that they induce a path. On a nonempty graph "
                    + "the clique ceiling is one if there is no induced three-vertex path and two "
                    + "otherwise. A color class has no induced three-vertex path exactly when "
                    + "its connected components are cliques. The two-coloring restricts to every "
                    + "induced subgraph. Conversely, testing the whole graph gives a coloring "
                    + "with at most two colors when it is nonempty. The empty graph admits the "
                    + "empty coloring. Its clique number is zero and its least positive palette "
                    + "is one, so it satisfies the equality precisely when the zero palette "
                    + "is admitted.",
                DescribeRole.Theorem, new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("cody-detore-2026-question-66"), ResolutionKind.Proved))),
        []));

    private static DocumentBlock Node(string id, string title, string declaration,
        Formula formula, string prose, DescribeRole role,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(Paper),
            Blocks(Paragraph(Text(prose))), role, openProblemResolutionClaim: resolution);

    private static Formula PerfectionDefinition()
    {
        var graph = F.Id("G");
        var vert = F.Id("V");
        var allowZero = F.Id("b");
        var omega = F.Id("w");
        var chi = F.Id("x");
        var count = F.Id("c");
        var admissible = SetOf("c", Nat(), Or(
            Call("HasColoring", graph, D(3), D(2), count),
            And(Eq(allowZero, Constant("true")),
                And(Call("IsEmpty", vert), Eq(count, D(0))))));
        var ceiling = Call("NatDiv", new Formula.Binary(omega, FormulaBinaryOperator.Add, D(1)), D(2));
        var extrema = And(Call("IsGreatest", Call("CliqueSize", graph, D(3), D(2)), omega),
            And(Call("IsLeast", admissible, chi), Eq(chi, ceiling)));
        return IffOf(Call("PerfectionEquality", graph, allowZero),
            Paren(ExistsOf("w", Nat(), ExistsOf("x", Nat(), extrema))));
    }

    private static Formula ClusterDefinition()
    {
        var vert = F.Id("V");
        var color = F.Id("f");
        var i = F.Id("i");
        var component = F.Id("C");
        var labels = Call("Fin", D(2));
        var fiber = SetOf("v", vert, Eq(new Formula.Apply(color, [F.Id("v")]), i));
        var induced = Call("induce", F.Id("G"), fiber);
        return Paren(ExistsOf("f", new Formula.TypeArrow(vert, labels),
            All("i", labels, All("C", Call("ConnectedComponent", induced),
                Call("IsClique", induced, Call("supp", component))))));
    }

    private static Formula ResultFormula()
    {
        var vertexSets = Call("Set", F.Id("V"));
        var set = F.Id("s");
        var induced = Call("induce", F.Id("G"), set);
        var literal = Call("PerfectionEquality", induced, Constant("false"));
        var nonempty = All("s", vertexSets, Imp(Call("Nonempty", set), literal));
        var conventional = All("s", vertexSets,
            Call("PerfectionEquality", induced, Constant("true")));
        var clusters = Call("ClusterBicolorable", F.Id("G"));
        return And(
            Paren(IffOf(Paren(nonempty), clusters)),
            And(Paren(IffOf(Paren(conventional), clusters)),
                new Formula.Not(Paren(All("s", vertexSets, literal)))));
    }

    private static Formula GraphParameters(Formula body) =>
        All("V", Constant("Type"), All("G", Call("SimpleGraph", F.Id("V")), body));
    private static Formula Nat() => Constant("Nat");
    private static Formula Constant(string name) => new Formula.NamedConstant(FormulaIdentifier.Create(name));
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);
    private static Formula ExistsOf(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), domain, body);
    private static Formula Paren(Formula body) => Seq(Open, body, Close);
    private static Formula SetOf(string name, Formula domain, Formula body) =>
        Seq(OpenBrace, F.Id(name), Sp, Colon, Sp, domain, Sp, Mid, Sp, body, CloseBrace);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);
    private static Formula Or(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Or, right);
    private static Formula Imp(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula IffOf(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Iff, right);
}
