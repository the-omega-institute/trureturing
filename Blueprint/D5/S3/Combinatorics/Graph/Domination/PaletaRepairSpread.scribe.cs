using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Domination;

internal sealed class PaletaRepairSpreadDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Domination/PaletaRepairSpread.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Hamming/paleta2026perfectcoderepair");

    private const string Problem = "Characterize the connected graphs with R_min(Γ) = R_max(Γ) < ∞, and determine whether σ_R(Γ) is unbounded among connected fully edge-repairable graphs.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The repair spread of perfect codes is unbounded even among connected fully edge-repairable quartic graphs.",
        H("Repair spread in cyclic quartic graphs"),
        Blocks(
            Node("Vertex", "Vertex type", VertexFormula(),
                "In the left summand, a(i,t) denotes vertex t of triangle i. The two right summands consist of the vertices b(i) and c(i)."),
            Node("cyclic", "Cyclic graph", GraphFormula(),
                "The undirected edges are the pairs in the display. The index permutation s is the cyclic successor finRotate on Fin k."),
            Node("cyclicDecidableAdj", "Decidable adjacency", All("k", Nat, Call("DecidableRel", Call("Adj", Graph))),
                "Compare the endpoint tags and their finite coordinates."),
            Node("transversal", "Triangle transversal", TransversalFormula(),
                "One vertex is selected from each triangle by the function f."),
            Node("bCode", "First bridge code", BridgeFormula("bCode", "b"),
                "Select the first endpoint of each bridge edge."),
            Node("cCode", "Second bridge code", BridgeFormula("cCode", "c"),
                "Select the second endpoint of each bridge edge."),
            Node("deleteEdge", "Single-edge deletion", DeleteFormula(),
                "Delete the unordered pair of endpoints from the edge set and retain the vertex type.",
                provenance: AssessedProvenance.FromLiterature(Source)),
            Node("FullyRepairable", "Full edge repairability", RepairableFormula(),
                "Every edge admits a surviving code. The existing IsPerfectCode predicate means that each closed neighborhood has exactly one member of the code.",
                provenance: AssessedProvenance.FromLiterature(Source)),
            Node("RepairCost", "Finite single-edge cost", CostFormula(),
                "The cost is attained and is least among the symmetric-difference sizes. If there is no repair, the paper assigns infinity and this predicate has no natural-number witness.",
                provenance: AssessedProvenance.FromLiterature(Source)),
            Node("CodeWorst", "Worst cost of one code", WorstFormula(),
                "For graphs with an edge and full repairability, this is the maximum over all edges. Either ordering of the endpoints describes the same deletion.",
                provenance: AssessedProvenance.FromLiterature(Source)),
            Node("RepairExtrema", "Extrema over the initial codes", ExtremaFormula(),
                "The lowest and highest attained worst costs range over all initial perfect codes. Finite vertex sets are represented by finsets.",
                provenance: AssessedProvenance.FromLiterature(Source)),
            Node("cyclic_family", "Exact classification and extrema", FamilyFormula(),
                "Every closed neighborhood contains a triangle and two bridge vertices, so the degree is four. The bridge edges join successive triangles. The three neighborhood equations make the numbers selected from the three vertex types constant around the cycle, and their sum is one. Theorem 42 gives the deletion criterion in degree four. In the count of closed neighborhoods centered at a surviving code, each deleted-edge endpoint in the code contributes a loss of one. The loss is divisible by five and at most two, so it vanishes. A transversal changes at most one representative to avoid the failed edge, with cost two when an endpoint was selected. Every surviving repair of a bridge code that meets the edge is disjoint from the initial code, with cost twice k. These two worst costs attain the limits of Corollary 43.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Source)),
            Node("repair_spread_unbounded", "Unbounded repair spread", UnboundedFormula(),
                "Problem 57, printed page 19. " + Problem + " The displayed statement answers the unboundedness clause. Here V is finite, G is simple and connected with an edge, and C is an initial perfect code. The extrema and their difference are natural numbers because full edge repairability makes every cost finite. Take k equal to M plus two and use the bridge edge at index zero to witness an edge. The equal-extrema characterization remains open in this settlement.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Source),
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("paleta-2026-problem-57-unbounded-repair-spread"),
                    ResolutionKind.Proved))), []));

    private static DocumentBlock Node(string name, string title, Formula formula, string explanation,
        DescribeRole role = DescribeRole.Definition, AssessedProvenance? provenance = null,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create("paleta-" + name.ToLowerInvariant().Replace('_', '-')), DeclarationHandle.Create(Prefix + name),
            H(title), StatementSource.FromAuthor(Disp(formula)), provenance ?? AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), role, resolution);

    private static Formula K => F.Id("k");
    private static Formula I => F.Id("i");
    private static Formula T => F.Id("t");
    private static Formula V => F.Id("V");
    private static Formula G => F.Id("G");
    private static Formula U => F.Id("u");
    private static Formula W => F.Id("v");
    private static Formula C => F.Id("C");
    private static Formula E => F.Id("D");
    private static Formula Lo => F.Id("l");
    private static Formula Hi => F.Id("h");
    private static Formula R => F.Id("r");
    private static Formula N => F.Id("n");
    private static Formula Nat => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Index => Call("Fin", K);
    private static Formula Tag => Call("Fin", D(3));
    private static Formula Vertices => Call("Vertex", K);
    private static Formula Graph => Call("cyclic", K);
    private static Formula GraphType => Call("SimpleGraph", V);
    private static Formula Codes => Call("Finset", V);
    private static Formula Selectors => Seq(Index, Sp, To, Sp, Tag);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula All(string name, Formula type, Formula body) =>
        Seq(Forall, Sp, Parenthesized(Seq(F.Id(name), Sp, Colon, Sp, type)), Comma, Sp, body);
    private static Formula Some(string name, Formula type, Formula body) =>
        Seq(Exists, Sp, Parenthesized(Seq(F.Id(name), Sp, Colon, Sp, type)), Comma, Sp, body);

    private static Formula Instance(Formula type, Formula body) =>
        Seq(OpenBracket, type, CloseBracket, Sp, body);

    private static Formula Lit(string name) => F.Id(name);
    private static Formula Parenthesized(Formula body) => Seq(Open, body, Close);
    private static Formula Eq(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Lt(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula Logic(Formula a, FormulaLogicOperator op, Formula b) =>
        new Formula.Logic(Parenthesized(a), op, Parenthesized(b));
    private static Formula And(Formula a, Formula b) => Logic(a, FormulaLogicOperator.And, b);
    private static Formula Or(Formula a, Formula b) => Logic(a, FormulaLogicOperator.Or, b);
    private static Formula Imp(Formula a, Formula b) => Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula Iff(Formula a, Formula b) => Logic(a, FormulaLogicOperator.Iff, b);
    private static Formula Product(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);
    private static Formula Sub(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula SetOf(string name, Formula type, Formula body) =>
        Seq(OpenBrace, Lit(name), Sp, Colon, Sp, type, Sp, Mid, Sp, body, CloseBrace);
    private static Formula EdgePair(Formula x, Formula y) => Seq(OpenBrace, x, Comma, Sp, y, CloseBrace);
    private static Formula Adj(Formula graph, Formula u, Formula v) => Call("Adj", graph, u, v);
    private static Formula Perfect(Formula graph, Formula code) => Call("IsPerfectCode", graph, code);
    private static Formula Endpoints(Formula body) => All("u", V, All("v", V, body));
    private static Formula ForGraph(Formula body) => All("V", Lit("Type"), All("G", GraphType, body));
    private static Formula WithEquality(Formula body) =>
        All("V", Lit("Type"), Instance(Call("DecidableEq", V), All("G", GraphType, body)));
    private static Formula Deleted => Call("deleteEdge", G, U, W);

    private static Formula VertexFormula() =>
        All("k", Nat, Eq(Vertices, Call("Sum", Call("Prod", Index, Tag), Call("Sum", Index, Index))));

    private static Formula GraphFormula()
    {
        Formula pair = EdgePair(U, W), a = Call("a", I, T), b = Call("b", I), c = Call("c", I);
        Formula aNext = Call("a", Call("s", I), T);
        Formula inner = Some("t", Tag, Some("w", Tag, And(new Formula.Not(Eq(T, Lit("w"))),
            Eq(pair, EdgePair(a, Call("a", I, Lit("w")))))));
        Formula arms = Some("t", Tag, Or(Eq(pair, EdgePair(a, b)), Eq(pair, EdgePair(aNext, c))));
        Formula edge = Some("i", Index, Or(inner, Or(arms, Eq(pair, EdgePair(b, c)))));
        return All("k", Nat, All("u", Vertices, All("v", Vertices, Iff(Adj(Graph, U, W), edge))));
    }

    private static Formula TransversalFormula()
    {
        Formula f = Lit("f"), y = Lit("y");
        Formula members = SetOf("y", Vertices, Some("i", Index, Eq(y, Call("a", I, Call("f", I)))));
        return All("k", Nat, All("f", Selectors, Eq(Call("transversal", f), members)));
    }

    private static Formula BridgeFormula(string code, string endpoint) =>
        All("k", Nat, Eq(Call(code, K), SetOf("y", Vertices, Some("i", Index, Eq(Lit("y"), Call(endpoint, I))))));

    private static Formula DeleteFormula()
    {
        Formula x = Lit("x"), y = Lit("y");
        Formula rhs = And(Adj(G, x, y), new Formula.Not(Eq(EdgePair(x, y), EdgePair(U, W))));
        return ForGraph(Endpoints(All("x", V, All("y", V, Iff(Adj(Deleted, x, y), rhs)))));
    }

    private static Formula RepairableFormula() => ForGraph(Iff(Call("FullyRepairable", G),
        Endpoints(Imp(Adj(G, U, W), Some("D", Codes, Perfect(Deleted, E))))));

    private static Formula CostFormula()
    {
        Formula distance = Call("card", Seq(C, Sp, Delta, Sp, E));
        Formula sizes = SetOf("n", Nat, Some("D", Codes, And(Perfect(Deleted, E), Eq(distance, N))));
        return WithEquality(All("C", Codes, Endpoints(All("r", Nat,
            Iff(Call("RepairCost", G, C, U, W, R), Call("IsLeast", sizes, R))))));
    }

    private static Formula WorstFormula()
    {
        Formula costs = SetOf("n", Nat, Some("u", V, Some("v", V,
            And(Adj(G, U, W), Call("RepairCost", G, C, U, W, N)))));
        return WithEquality(All("C", Codes, All("r", Nat,
            Iff(Call("CodeWorst", G, C, R), Call("IsGreatest", costs, R)))));
    }

    private static Formula ExtremaFormula()
    {
        Formula costs = SetOf("n", Nat, Some("C", Codes, And(Perfect(G, C), Call("CodeWorst", G, C, N))));
        return WithEquality(All("l", Nat, All("h", Nat, Iff(Call("RepairExtrema", G, Lo, Hi),
            And(Call("IsLeast", costs, Lo), Call("IsGreatest", costs, Hi))))));
    }

    private static Formula FamilyFormula()
    {
        Formula cases = Or(Eq(C, Call("bCode", K)), Or(Eq(C, Call("cCode", K)),
            Some("f", Selectors, Eq(C, Call("transversal", Lit("f"))))));
        Formula classification = All("C", Call("Finset", Vertices), Iff(Perfect(Graph, C), cases));
        Formula order = Eq(Call("card", Vertices), Product(D(5), K));
        Formula degree = All("u", Vertices, Eq(Call("degree", Graph, U), D(4)));
        Formula extrema = Call("RepairExtrema", Graph, D(2), Product(D(2), K));
        return All("k", Nat, Imp(Lt(D(0), K), And(order, And(Call("Connected", Graph),
            And(degree, And(classification, And(Call("FullyRepairable", Graph), extrema)))))));
    }

    private static Formula UnboundedFormula()
    {
        Formula m = Lit("M");
        Formula conditions = And(Call("Connected", G), And(Some("u", V, Some("v", V, Adj(G, U, W))),
            And(Some("C", Codes, Perfect(G, C)), And(Call("FullyRepairable", G),
                And(Call("RepairExtrema", G, Lo, Hi), Lt(m, Sub(Hi, Lo)))))));
        return All("M", Nat, Some("V", Lit("Type"), Instance(Call("Fintype", V),
            Instance(Call("DecidableEq", V), Some("G", GraphType, Some("l", Nat, Some("h", Nat, conditions)))))));
    }
}
