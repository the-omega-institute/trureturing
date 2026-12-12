using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.PowerGraphs;

internal sealed class CyclePowerClassificationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/PowerGraphs/CyclePowerClassification.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/AdjacencyProduct/vasilev2026cyclepowers");

    public DocumentDefinition Create()
    {
        var n = F.Id("n");
        var s = F.Id("s");
        var k = F.Id("k");
        var u = F.Id("U");
        var vertices = Call("Fin", n);
        var subsets = Call("Finset", vertices);
        var graph = Call("metricPower", n, s);
        var cyclePower = Call("graphPower", Call("cycleGraph", n), s);
        var vertexSet = Call("toSet", u);
        var graphOrder = AtMost(D(2), n);
        var graphPowerEdges = InducedEdgeCard(cyclePower, u);
        var complement = new Formula.Power(u, F.Id("c"));
        var size = Card(u);
        var complementSize = Card(complement);
        var smaller = Call("smallerSide", u);
        var edges = Call("edgeCount", n, s, u);
        var interval = Call("IsCyclicInterval", u);
        var maximizer = Call("IsEdgeMaximizer", s, u);
        var clique = Call("IsClique", graph, vertexSet);
        var shorterClique = Call("IsClique", graph, Call("toSet", smaller));
        var degree = Mul(D(2), s);
        var shortOrder = AtMost(n, Add(degree, D(1)));
        var regularOrder = Less(degree, n);
        var shortSize = AtMost(size, Add(s, D(1)));
        var smallerSize = AtMost(Card(smaller), Add(s, D(1)));
        var signedOffsets = Or(Eq(smaller, Emptyset), Call("HasSignedOffsets", s, smaller));
        var maximizingCases = Call("ite", shortOrder, F.Id("True"),
            Call("ite", smallerSize, signedOffsets, interval));
        var positivePower = Less(D(0), s);
        var interiorOrder = AtMost(Add(degree, D(3)), n);
        var chosenSize = Eq(size, k);
        var bound = IntervalBound(s, k);
        var interior = Implies(AtMost(Add(s, D(1)), k), Implies(AtMost(Add(s, D(1)), Sub(n, k)),
            All("U", subsets, Implies(chosenSize,
                And(AtMost(edges, bound), IffOf(Eq(edges, bound), interval))))));
        var attainment = Implies(AtMost(Add(s, D(1)), k), Implies(AtMost(Add(s, D(1)), Sub(n, k)),
            ExistsIn("U", subsets, And(chosenSize, Eq(edges, bound)))));
        var strictGap = All("U", subsets,
            Implies(AtMost(Add(s, D(1)), size), Implies(AtMost(Add(s, D(1)), complementSize),
                Implies(new Formula.Not(interval),
                    AtMost(edges, Sub(IntervalBound(s, size), D(1)))))));
        var maximum = Call("maxEdgeCount", n, s, k);
        var maximumSpec = And(
            All("U", subsets, Implies(chosenSize, AtMost(edges, maximum))),
            ExistsIn("U", subsets, And(chosenSize, Eq(edges, maximum))));
        var maximumAtSize = Call("maxEdgeCount", n, s, size);
        var v = F.Id("V");
        var graphPowerMaximizer = All("V", subsets,
            Implies(Eq(Card(v), size), AtMost(InducedEdgeCard(cyclePower, v), graphPowerEdges)));
        var graphPowerClassification = And(IffOf(graphPowerMaximizer, Eq(graphPowerEdges, maximumAtSize)),
            IffOf(graphPowerMaximizer, maximizingCases));
        var evenVertices = Call("Fin", Add(degree, D(2)));
        var x = F.Id("x");
        var transversal = All("x", evenVertices,
            IffOf(Member(x, u), new Formula.Not(Member(Call("antipode", x), u))));

        return DocumentDefinition.Create(ScribeNode.Create(
            "Sharp induced-edge counts and equality cases for powers of a cycle.",
            H("Maximizers of induced edges in powers of cycles"),
            Blocks(
                Paragraph(DefinitionDsl.Text(
                    "Vasilev's Theorem 1 establishes interval optimality. The next paragraph on printed "
                    + "page 79 asks which sets attain the maximum. "
                    + "The graph metricPower(n,s) joins distinct vertices of Fin n at cyclic distance at most s. "
                    + "For n at least two this agrees with the shortest-walk graph power of the cycle, "
                    + "using the separate two-vertex graph equality at n = 2. "
                    + "The function edgeCount counts unordered induced edges. The predicate IsCyclicInterval "
                    + "includes the empty set and the consecutive sets in modular order. Subtraction on counts "
                    + "and size parameters is natural-number subtraction.")),
                Node("edgeCount_eq_card_graphPower_edgeSet", "The count in the graph power",
                    ForPower(Implies(graphOrder, All("U", subsets, Eq(edges, graphPowerEdges)))),
                    "The right-hand side is Nat.card of the induced shortest-walk graph power's undirected "
                    + "edge set. The equality uses the two-vertex graph correspondence at n = 2 and the "
                    + "general cyclic distance correspondence at n at least three."),
                Node("edgeCount_le_interval_bound_sub_one", "A noninterval loses at least one edge",
                    ForPower(Implies(positivePower, Implies(interiorOrder, strictGap))),
                    "At order above 2s+3, keep four points alternating in color and remove a surplus "
                    + "point while preserving at least s+1 in each color. Relabeling the survivors in order "
                    + "can only shorten cyclic distances. The opposite color keeps its size and all old edges. "
                    + "Deficit is half the cut count on both colors, so it cannot increase at deletion. "
                    + "At order 2s+3 the complement graph is an odd cycle with step s+1. A clique of size "
                    + "s+1 has one gap of three and all other gaps of two in step order. Two steps give "
                    + "one backward step in the original order, forcing an interval. The coloring at this order "
                    + "retains the alternating quadruple, with two points of each color. The smaller color "
                    + "class therefore fails to be an interval and has a strictly larger deficit."),
                Node("interior_edgeCount_classification", "Sharp interior bound and equality cases",
                    ForPower(All("k", Naturals(), Implies(positivePower, Implies(interiorOrder, interior)))),
                    "The complement has at least s+1 vertices. In forward interval coordinates, "
                    + "each difference d from one to s contributes k-d edges. The complement-size "
                    + "bound rules out extra edges from the way around the circle across the complement. "
                    + "The same count applies to intervals that wrap in the original coordinates. "
                    + "The strict deficit for a noninterval gives the reverse implication."),
                Node("exists_interior_edgeCount_eq", "Attainment at every interior size",
                    ForPower(All("k", Naturals(), Implies(positivePower, Implies(interiorOrder, attainment)))),
                    "The first k positions form a cyclic interval of cardinality k and attain the bound."),
                Node("isEdgeMaximizer_iff_isCyclicInterval", "Interior maximizers are intervals",
                    ForPower(Implies(positivePower, Implies(interiorOrder, All("U", subsets,
                        Implies(AtMost(Add(s, D(1)), size), Implies(AtMost(Add(s, D(1)), complementSize),
                            IffOf(maximizer, interval))))))),
                    "Attainment makes equality with the sharp bound equivalent to maximality among sets of the same size."),
                Node("metricPower_eq_top_of_le", "The complete graph at short orders",
                    ForPower(Implies(shortOrder, Eq(graph, Call("Top", Call("SimpleGraph", vertices))))),
                    "Top denotes the complete simple graph on the displayed vertex type. Under this order bound "
                    + "the shorter separation between any two vertices is at most s."),
                Node("edgeCount_eq_choose_two_of_cycle_le", "Edge count at short orders",
                    ForPower(Implies(shortOrder, All("U", subsets, Eq(edges, ChooseTwo(size))))),
                    "Every unordered pair of distinct vertices in the set contributes an edge."),
                Node("isEdgeMaximizer_of_cycle_le", "Every set is optimal at short orders",
                    ForPower(Implies(shortOrder, All("U", subsets, maximizer))),
                    "The count in the complete graph depends only on cardinality."),
                Node("edgeCount_le_choose_two", "The pair-count upper bound",
                    ForPower(All("U", subsets, AtMost(edges, ChooseTwo(size)))),
                    "Induced edges are unordered pairs of distinct selected vertices."),
                Node("edgeCount_eq_choose_two_iff", "Equality in the pair-count bound",
                    ForPower(All("U", subsets, IffOf(Eq(edges, ChooseTwo(size)), clique))),
                    "Equality means that every pair of distinct selected vertices is adjacent. "
                    + "The expression toSet views the finset as a set of vertices."),
                Node("isClique_of_isCyclicInterval_of_card_le", "Short cyclic intervals are cliques",
                    ForPower(All("U", subsets, Implies(interval, Implies(shortSize, clique)))),
                    "Two forward offsets in an interval of at most s+1 positions differ by at most s."),
                Node("edgeCount_of_isCyclicInterval_of_card_le", "Edge count of a short interval",
                    ForPower(All("U", subsets, Implies(interval, Implies(shortSize, Eq(edges, ChooseTwo(size)))))),
                    "The short interval attains the pair-count bound."),
                Node("isEdgeMaximizer_iff_isClique_of_card_le", "Maximizers at clique sizes",
                    ForPower(All("U", subsets, Implies(shortSize, IffOf(maximizer, clique)))),
                    "An interval of the same size attains the pair-count bound, and equality characterizes cliques."),
                Node("isEdgeMaximizer_compl_iff", "Complementation preserves maximality",
                    ForPower(Implies(regularOrder, All("U", subsets,
                        IffOf(Call("IsEdgeMaximizer", s, complement), maximizer)))),
                    "For fixed size the induced-edge count is maximized exactly when the cut count is minimized. "
                    + "Complementation preserves the cut count and sends all sets of a given size bijectively to sets "
                    + "of the complementary size."),
                Node("card_smallerSide", "Size of the smaller color",
                    All("n", Naturals(), All("U", subsets, Eq(Card(smaller), Call("min", size, Sub(n, size))))),
                    "The smaller side is the original set in a tie."),
                Node("isEdgeMaximizer_iff_smallerSide_isClique", "The smaller-side clique criterion",
                    ForPower(Implies(regularOrder, All("U", subsets,
                        Implies(smallerSize, IffOf(maximizer, shorterClique))))),
                    "Use the clique-size criterion on the smaller side. The two colors have equivalent maximality "
                    + "in the regular graph."),
                Node("isEdgeMaximizer_iff_smallerSide_hasSignedOffsets", "Signed offsets at clique sizes",
                    ForPower(Implies(regularOrder, All("U", subsets,
                        Implies(smallerSize, IffOf(maximizer, signedOffsets))))),
                    "For a nonempty smaller side, choose an anchor a and magnitude sets P and Q in {1,...,s} "
                    + "with card(P) + card(Q) equal to one less than the size of the smaller side. The vertices "
                    + "are a, the points a+p for p in P, and the points a-q for q in Q, computed modulo n. "
                    + "Under 2s < n the two sets of shifted vertices are disjoint, and P and Q may share "
                    + "magnitudes. Each opposite-sign pair p,q must satisfy p+q <= s or n-s <= p+q."),
                Node("isEdgeMaximizer_iff_antipodal_transversal", "Antipodal transversals at the middle size",
                    All("s", Naturals(), All("U", Call("Finset", evenVertices),
                        Implies(Eq(size, Add(s, D(1))), IffOf(maximizer, transversal)))),
                    "At order 2s+2, the shift by s+1 exchanges antipodal partners. The only missing edges "
                    + "between distinct vertices are the antipodal pairs. An optimal set of size s+1 is a clique "
                    + "and therefore takes exactly one point from each pair."),
                Node("isEdgeMaximizer_classification", "Classification at every size for positive radius",
                    ForPower(Implies(positivePower, All("U", subsets, IffOf(maximizer, maximizingCases)))),
                    "Every set is optimal in the complete graph. At larger orders the smaller-side size decides "
                    + "which criterion applies. The signed-offset criterion includes an empty smaller side and "
                    + "applies at size s+1, where the interval criterion also holds for orders at least 2s+3."),
                Node("graphPower_isEdgeMaximizer_classification", "Classification in the shortest-walk graph power",
                    ForPower(Implies(graphOrder, Implies(positivePower, All("U", subsets, graphPowerClassification)))),
                    "Among sets of the same size, maximality in graphPower of cycleGraph is equivalent both "
                    + "to attaining maxEdgeCount and to satisfying the stated complete, signed-offset, or "
                    + "cyclic-interval case. The count uses Nat.card of the induced undirected edge set."),
                Node("maxEdgeCount_spec", "The maximum at every feasible size",
                    ForPower(All("k", Naturals(), Implies(positivePower, Implies(AtMost(k, n), maximumSpec)))),
                    "At order at most 2s+1 the value is choose(k,2). At larger orders, let m be the smaller of "
                    + "k and n-k. The value is sk minus the deficit, which is sm minus choose(m,2) for "
                    + "m at most s+1 and choose(s+1,2) for larger m."),
                Node("isEdgeMaximizer_iff_edgeCount_eq_maxEdgeCount", "Maximality by the exact count",
                    ForPower(Implies(positivePower, All("U", subsets, IffOf(maximizer, Eq(edges, maximumAtSize))))),
                    "At the set's own size, the stated maximum bounds every competitor and is attained."),
                Node("edgeCount_eq_maxEdgeCount_of_isCyclicInterval", "Every cyclic interval attains the maximum",
                    ForPower(Implies(positivePower, All("U", subsets, Implies(interval, Eq(edges, maximumAtSize))))),
                    "This holds for every positive radius, including the empty interval and long intervals "
                    + "with short complements. In the small-side case the smaller side is an interval and "
                    + "hence a clique. Together with the count correspondence this gives interval optimality "
                    + "in the shortest-walk graph power for n at least two.")),
            [
                DocumentEdge.Dependency.Create(
                    GidRef.Create("D5/S3/Combinatorics/Graph/Walks/MatchingCliqueCycle")),
                DocumentEdge.Dependency.Create(
                    GidRef.Create("D5/S3/Combinatorics/Graph/WellCoveredPowerCliqueProduct")),
                DocumentEdge.Dependency.Create(
                    GidRef.Create("D5/S3/Combinatorics/Graph/ZeroForcing/GridPowerZeroForcingRefutation"))
            ]));
    }

    private static DocumentBlock Node(string name, string title, Formula statement, string prose,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create("cycle-power-" + name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Owner + name), H(title), StatementSource.FromAuthor(Disp(statement)),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(DefinitionDsl.Text(prose))), DescribeRole.Theorem, resolution);

    private static Formula Naturals() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula ForPower(Formula body) => All("n", Naturals(), All("s", Naturals(), body));
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula ExistsIn(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula Card(Formula set) => Call("card", set);
    private static Formula InducedEdgeCard(Formula graph, Formula subset) =>
        Card(Call("edgeSet", Call("induce", graph, Call("toSet", subset))));
    private static Formula ChooseTwo(Formula size) => Call("choose", size, D(2));
    private static Formula IntervalBound(Formula s, Formula k) => Sub(Mul(s, k), ChooseTwo(Add(s, D(1))));
    private static Formula Add(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Sub(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula Mul(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);
    private static Formula Eq(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Less(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula AtMost(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Member(Formula element, Formula set) =>
        new Formula.Relation(element, FormulaRelationOperator.MemberOf, set);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Or(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Or, b);
    private static Formula Implies(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula IffOf(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Iff, b);
}
