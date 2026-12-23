using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.IntervalGraphs;

internal sealed class ExternallySupportedIndependenceDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/IntervalGraphs/ExternallySupportedIndependence.";
    private static readonly LibraryNoteRef Question = LibraryNoteRef.Create("D5/L/Computability/bozovicdraveckelenc2026externally");
    private static readonly LibraryNoteRef Recognition = LibraryNoteRef.Create("D5/L/Computability/boothlueker1976pqtrees");
    private static readonly LibraryNoteRef CliqueOrder = LibraryNoteRef.Create("D5/L/Computability/fulkersongross1965interval");
    private static readonly Formula V = F.Id("V"), A = F.Id("A"), G = F.Id("G"), I = F.Id("I");
    private static readonly Formula B = F.Id("B"), S = F.Id("D"), T = F.Id("T");
    private static readonly Formula L = F.Id("l"), R = F.Id("r");
    private static readonly Formula P = F.Id("p"), Q = F.Id("a"), U = F.Id("b");
    private static readonly Formula M = F.Id("M"), K = F.Id("k"), N = Call("card", V);
    private static readonly Formula X = F.Id("u"), Y = F.Id("v");
    private static readonly Formula VertexType = Call("Type", F.Id("i")), EndpointType = Call("Type", F.Id("j"));
    private static readonly Formula Nat = Call("Nat"), Vertices = Call("Finset", V);
    private static readonly Formula Labels = Call("Representation", V);
    private static readonly Formula Zero = D(0), One = D(1);
    private static readonly Formula EndpointMap = new Formula.TypeArrow(V, A);
    private static readonly Formula Order = All("v", V, LeqOf(At(L, Y), At(R, Y)));
    private static readonly Formula SourceGraph = Call("originalGraph", L, R);
    private static readonly Formula Score = Call("solve", L, R);
    private static readonly Formula Metered = Call("solveMetered", L, R);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite labelled closed intervals may be nested, coincide, touch at an endpoint, or consist of a single point. The solver returns the exact optimum cardinality. The proof certifies an attaining set.",
        H("Externally supported independence on interval graphs"),
        Blocks(
            Paragraph(Text("For a support set D, remove its closed neighborhood and take all isolated vertices of the induced residual graph. Conversely, the complement of the closed neighborhood of an ESI set supports every selected vertex in the residual. The threshold equivalence holds on every finite simple graph.")),
            Definition("esi-predicate", "IsESI", "Externally supported independence",
                FiniteGraph(All("B", Vertices, IffOf(Esi(G, B),
                    And(Call("IsIndepSet", G, B),
                        All("v", V, Then(Some("u", V, And(Member(X, B), Adj(G, X, Y))),
                            Some("d", V, And(Adj(G, Y, F.Id("d")),
                                And(NotOf(Member(F.Id("d"), B)),
                                    All("u", V, Then(Member(X, B), NotOf(Adj(G, X, F.Id("d")))))))))))))),
                "Every neighbor of the independent set has a neighbor outside its closed neighborhood.", AssessedProvenance.FromLiterature(Question)),
            Definition("residual", "residual", "Residual after deleting the support neighborhood",
                GraphScope(All("D", Vertices, All("v", V, IffOf(Member(Y, Residual(G, S)),
                    And(NotOf(Member(Y, S)), All("u", V, Then(Member(X, S), NotOf(Adj(G, X, Y))))))))),
                "A retained vertex is outside D and has no neighbor in D."),
            Definition("isolated", "isolated", "Isolated vertices of an induced subgraph",
                GraphScope(All("D", Vertices, All("v", V, IffOf(Member(Y, Isolates(G, S)),
                    And(Member(Y, S), All("u", V, Then(Member(X, S), NotOf(Adj(G, Y, X))))))))),
                "Restrict the adjacency test to the given induced vertex set."),
            Theorem("support-isolates", "isolated_residual_isESI", "Every support set yields an ESI set",
                GraphScope(All("D", Vertices, Esi(G, Isolates(G, Residual(G, S))))),
                "Residual isolation forces the neighbors of selected vertices into the open neighborhood of the support."),
            Theorem("support-converse", "esi_subset_residual_isolates", "An ESI set survives in the residual isolates",
                GraphScope(All("B", Vertices, Then(Esi(G, B), SubsetOf(B, Isolates(G, Residual(G, Residual(G, B))))))),
                "Use the complement of the closed neighborhood of B as the support."),
            Theorem("support-threshold", "esi_threshold_iff", "Threshold reduction to residual isolates",
                GraphScope(All("k", Nat, IffOf(Threshold(G),
                    Some("D", Vertices, LeqOf(K, Call("card", Isolates(G, Residual(G, S)))))))),
                "The two constructive directions give the same feasible thresholds."),

            Paragraph(Text("The interval dynamic program decomposes the support into strictly separated components. A feasible span is covered on the integer grid by labels contained in it. Even ranks leave a grid point between distinct consecutive endpoints. Isolation contributes independently in each open gap.")),
            Definition("grid-coverage", "covers", "Integer grid coverage",
                IntervalScope(All("D", Vertices, All("a", Nat, All("b", Nat, IffOf(Cover(S),
                    All("x", Nat, Then(And(Less(F.Id("x"), Add(U, One)), LeqOf(Q, F.Id("x"))),
                        Some("d", V, And(Member(F.Id("d"), S),
                            And(LeqOf(LeftOf(F.Id("d")), F.Id("x")), LeqOf(F.Id("x"), RightOf(F.Id("d")))))))))))),
                    needsEquality: false),
                "Use every integer from a through b, including both endpoints."),
            Definition("feasible-spans", "feasible", "Feasible support spans",
                IntervalScope(All("a", Nat, All("b", Nat,
                    IffOf(Feasible(), And(LeqOf(Q, U), Cover(Call("contained", I, Q, U)))))), needsEquality: false),
                "The contained family consists of all input intervals whose left endpoints are at least a and right endpoints are at most b."),
            Theorem("cover-avoidance", "avoids_cover_iff", "Avoiding a covered span",
                IntervalScope(All("D", Vertices, All("a", Nat, All("b", Nat,
                    Then(LeqOf(Q, U), Then(SubsetOf(S, Call("contained", I, Q, U)), Then(Cover(S),
                        All("v", V, IffOf(All("d", V, Then(Member(F.Id("d"), S), NotOf(Meets(F.Id("d"), Y)))),
                            Or(Less(RightOf(Y), Q), Less(U, LeftOf(Y))))))))))), needsEquality: false),
                "Every vertex avoiding the support is strictly on one side of a covered span."),
            Theorem("input-endpoints", "feasible_endpoints", "Feasible spans use input endpoints",
                IntervalScope(All("a", Nat, All("b", Nat, Then(Feasible(),
                    And(Some("u", V, Equal(LeftOf(X), Q)), Some("v", V, Equal(RightOf(Y), U)))))), needsEquality: false),
                "Coverage at the two endpoints finds intervals attaining those endpoints."),
            Theorem("first-component", "first_component", "Extracting the first support component",
                IntervalScope(All("D", Vertices, Then(Call("Nonempty", S), Some("a", Nat, Some("b", Nat,
                    And(LeqOf(Q, U), And(Feasible(), And(
                        Some("d", V, And(Member(F.Id("d"), S), Equal(LeftOf(F.Id("d")), Q))),
                        And(Some("d", V, And(Member(F.Id("d"), S), Equal(RightOf(F.Id("d")), U))),
                            And(Cover(Call("inter", S, Call("contained", I, Q, U))),
                                All("d", V, Then(Member(F.Id("d"), S),
                                    Or(Member(F.Id("d"), Call("contained", I, Q, U)), Less(U, LeftOf(F.Id("d")))))))))))))))),
                "Choose the minimum support left endpoint and the largest support right endpoint reached by full coverage."),
            Theorem("gap-additivity", "score_split", "The first component splits the score",
                IntervalScope(All("p", Nat, All("a", Nat, All("b", Nat, All("D", Vertices, All("T", Vertices,
                    Then(Less(P, Q), Then(LeqOf(Q, U), Then(SubsetOf(S, Call("contained", I, Q, U)), Then(Cover(S),
                        Then(All("v", V, Then(Member(Y, T), Less(U, LeftOf(Y)))),
                            Equal(Call("score", I, P, Seq(S, Sp, Cup, Sp, T)),
                                Add(Call("reward", I, P, Q), Call("score", I, U, T)))))))))))))),
                "Residual intervals in the gap and in the remaining suffix have no cross edges."),
            Theorem("last-gap", "score_empty", "Empty support leaves the last gap",
                IntervalScope(All("p", Nat, All("M", Nat, Then(Bounded(),
                    Equal(Call("score", I, P, Emptyset), Call("reward", I, P, Add(M, One))))))),
                "The upper endpoint bound makes the right sentinel strict."),
            Theorem("table-invariant", "table_exact", "Suffix table bound and attainment",
                IntervalScope(All("M", Nat, Then(Bounded(), All("k", Nat, Then(LeqOf(K, Add(M, One)),
                    All("p", Nat, Then(LeqOf(Subtract(Add(M, One), K), P), Then(LeqOf(P, M),
                        TableInvariant())))))))),
                "Each stored entry bounds all admissible support sets and has an attaining support set. The recurrence chooses a feasible next component, adds the preceding gap score and reads the stored suffix; it also considers stopping with the last gap."),
            Theorem("grid-optimum", "optimum_exact", "The grid score gives the attained ESI optimum",
                IntervalScope(All("M", Nat, Then(Bounded(), Then(Positive(),
                    Exact(Call("graph", I), Call("optimum", I, M)))))),
                "Positive left endpoints make zero the initial boundary."),
            Theorem("grid-threshold", "optimum_threshold", "The grid optimum decides each threshold",
                IntervalScope(All("M", Nat, Then(Bounded(), Then(Positive(), All("k", Nat,
                    IffOf(LeqOf(K, Call("optimum", I, M)), Threshold(Call("graph", I)))))))),
                "The optimal value bounds every ESI set and is attained."),

            Paragraph(Text("Rank compression gives two times the number of strictly smaller distinct endpoints plus two. The resulting natural endpoints are positive and at most four times the number of labels plus two.")),
            Theorem("compression-overlap", "compress_meets", "Rank compression preserves intersection",
                OrdinaryEndpoints(OrderedEndpoints(All("u", V, All("v", V, IffOf(Call("meets", Call("compress", L, R), X, Y), Overlap())))), needsEquality: false),
                "The closed-interval comparisons preserve equality and order."),
            Theorem("compression-graph", "compress_graph", "Rank compression preserves the labelled graph",
                OrdinaryEndpoints(OrderedEndpoints(Equal(Call("graph", Call("compress", L, R)), SourceGraph)), needsEquality: false),
                "Distinct labels are adjacent exactly when their intervals intersect."),
            Definition("solve", "solve", "The executable represented optimum",
                OrdinaryEndpoints(OrderedEndpoints(Equal(Score,
                    Call("optimum", Call("compress", L, R), Add(Multiply(D(4), N), D(2)))))),
                "The suffix table starts at the zero sentinel. Its first cell is the optimum."),
            Theorem("represented-threshold", "solve_threshold", "The solver decides each represented threshold",
                OrdinaryEndpoints(OrderedEndpoints(All("k", Nat, IffOf(LeqOf(K, Score), Threshold(SourceGraph))))),
                "The statement covers every natural threshold, including zero."),
            Theorem("graph-threshold", "solve_graph_threshold", "Threshold transfer to matching adjacency",
                OrdinaryEndpoints(All("G", Call("SimpleGraph", V), OrderedEndpoints(Then(All("u", V, All("v", V,
                    IffOf(Adj(G, X, Y), And(Seq(X, Sp, Neq, Sp, Y), Overlap())))),
                    All("k", Nat, IffOf(LeqOf(K, Score), Threshold(G))))))),
                "The graph is supplied with a matching interval representation. In the adjacency-list application, Booth–Lueker PQ-tree recognition and a consecutive maximal-clique order supply this representation externally. Each vertex interval runs from its first clique position to its last.",
                [Question, Recognition, CliqueOrder]),
            Theorem("represented-optimum", "solve_exact", "The solver gives the exact attained optimum",
                OrdinaryEndpoints(OrderedEndpoints(Exact(SourceGraph, Score))),
                "The executable result is a cardinality. The existential conclusion certifies attainment."),

            Paragraph(Text("The metered fold adds fixed charges for candidate pairs, finite coverage scans, gap isolation checks and list lookups. The operation model gives unit cost to rank accesses and arithmetic on ranks and counts. An additional factor budgets repeated rank computation when input comparisons, endpoint lookup and vertex equality are primitive. The stated bounds concern those charges. Readout notation suppresses the proof argument certifying that each left endpoint is at most its right endpoint. A separate mathematical algorithm computes gap weights and feasible spans by sweeps in quadratic word time and linear working space, including witness recovery.")),
            Theorem("metered-table-value", "tableMetered_value", "The metered table has the same scores",
                IntervalScope(All("M", Nat, All("k", Nat,
                    Equal(Call("fst", Call("tableMetered", I, M, K)), Call("table", I, M, K))))),
                "The combined fold takes the maximum of the scores and adds the charges."),
            Theorem("rank-access-work", "polynomial_work", "Quintic bound with unit rank access",
                IntervalScope(All("M", Nat, Then(LeqOf(M, Add(Multiply(D(4), N), D(2))),
                    LeqOf(Call("snd", Call("tableMetered", I, M, Add(M, One))), Quintic())))),
                "There are at most M plus one rows and the square of M plus one candidate pairs per row."),
            Definition("solve-metered", "solveMetered", "Optimum and charge from the metered table",
                Endpoints(MeteredDefinition()),
                "The first component is the first score from the rank-bounded table. The second component carries the accumulated charge."),
            Theorem("metered-threshold", "solveMetered_exact", "Metered correctness and the quintic bound",
                Endpoints(All("k", Nat, And(IffOf(LeqOf(K, Call("fst", Metered)), Threshold(SourceGraph)),
                    LeqOf(Call("snd", Metered), Quintic())))),
                "The same metered run gives the exact decision value and the representation-level charge.",
                resolution: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("bozovic-dravec-kelenc-question-1"), ResolutionKind.Proved)),
            Theorem("rank-recomputation-work", "polynomial_comparisons", "Polynomial bound with repeated rank computation",
                Endpoints(LeqOf(Call("comparisonBudget", L, R),
                    Multiply(D(4, 1, 9, 4, 3, 0, 4), new Formula.Power(Add(N, One), D(7))))),
                "The comparison budget multiplies the representation-level charge by 64 times the square of the vertex count plus one."))));

    private static DocumentBlock DescribeResult(string id, string name, string title, Formula statement,
        string narrative, DescribeRole role, AssessedProvenance provenance, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + name), H(title),
            StatementSource.FromAuthor(Disp(statement)),
            provenance,
            Blocks(Paragraph(Text(narrative))), role, resolution);

    private static DocumentBlock Definition(string id, string name, string title, Formula statement, string narrative, AssessedProvenance? provenance = null) =>
        DescribeResult(id, name, title, statement, narrative, DescribeRole.Definition,
            provenance ?? AssessedProvenance.FromRepo());

    private static DocumentBlock Theorem(string id, string name, string title, Formula statement,
        string narrative, LibraryNoteRef[]? sources = null, OpenProblemResolutionClaim? resolution = null) =>
        DescribeResult(id, name, title, statement, narrative, DescribeRole.Theorem,
            AssessedProvenance.FromRepo(sources ?? []), resolution);

    private static Formula Call(string name, params Formula[] args) =>
        args.Length == 0 ? new Formula.NamedConstant(FormulaIdentifier.Create(name))
            : new Formula.Apply(new Formula.NamedConstant(FormulaIdentifier.Create(name)), [.. args]);
    private static Formula At(Formula f, Formula x) => new Formula.Apply(f, [x]);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Some(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula Instance(Formula type, Formula body) => Seq(OpenBracket, type, CloseBracket, Sp, body);
    private static Formula FiniteScope(Formula body, bool needsEquality = true) =>
        All("V", VertexType, Instance(Call("Fintype", V),
            needsEquality ? Instance(Call("DecidableEq", V), body) : body));
    private static Formula FiniteGraph(Formula body) => All("V", VertexType, All("G", Call("SimpleGraph", V), body));
    private static Formula GraphScope(Formula body) =>
        FiniteScope(All("G", Call("SimpleGraph", V), Instance(Call("DecidableRel", Call("Adj", G)), body)));
    private static Formula IntervalScope(Formula body, bool needsEquality = true) =>
        FiniteScope(All("I", Labels, body), needsEquality);
    private static Formula Endpoints(Formula body) =>
        FiniteScope(All("A", EndpointType, Instance(Call("LinearOrder", A), OrderedEndpoints(body))));
    private static Formula OrdinaryEndpoints(Formula body, bool needsEquality = true)
    {
        var ordered = Instance(Call("LinearOrder", A), body);
        return All("V", VertexType, All("A", EndpointType, Instance(Call("Fintype", V),
            needsEquality ? Instance(Call("DecidableEq", V), ordered) : ordered)));
    }
    private static Formula OrderedEndpoints(Formula body) =>
        All("l", EndpointMap, All("r", EndpointMap, Then(Order, body)));

    private static Formula Then(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Or(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Or, b);
    private static Formula IffOf(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Iff, b);
    private static Formula NotOf(Formula a) => new Formula.Not(a);
    private static Formula Equal(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula LeqOf(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Less(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula Member(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.MemberOf, b);
    private static Formula SubsetOf(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.SubsetOf, b);
    private static Formula Add(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Subtract(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula Multiply(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);

    private static Formula Esi(Formula g, Formula b) => Call("IsESI", g, b);
    private static Formula Adj(Formula g, Formula u, Formula v) => Call("Adj", g, u, v);
    private static Formula Residual(Formula g, Formula d) => Call("residual", g, d);
    private static Formula Isolates(Formula g, Formula d) => Call("isolated", g, d);
    private static Formula Meets(Formula u, Formula v) => Call("meets", I, u, v);
    private static Formula LeftOf(Formula v) => Call("left", I, v);
    private static Formula RightOf(Formula v) => Call("right", I, v);
    private static Formula Cover(Formula d) => Call("covers", I, d, Q, U);
    private static Formula Feasible() => Call("feasible", I, Q, U);
    private static Formula Bounded() => All("v", V, LeqOf(RightOf(Y), M));
    private static Formula Positive() => All("v", V, Less(Zero, LeftOf(Y)));
    private static Formula Overlap() => And(LeqOf(At(L, X), At(R, Y)), LeqOf(At(L, Y), At(R, X)));
    private static Formula Threshold(Formula graph) =>
        Some("B", Vertices, And(Esi(graph, B), LeqOf(K, Call("card", B))));
    private static Formula Exact(Formula graph, Formula value) =>
        And(All("B", Vertices, Then(Esi(graph, B), LeqOf(Call("card", B), value))),
            Some("B", Vertices, And(Esi(graph, B), Equal(Call("card", B), value))));
    private static Formula Quintic() => Multiply(D(6, 5, 5, 3, 6), new Formula.Power(Add(N, One), D(5)));
    private static Formula MeteredDefinition()
    {
        var bound = Add(Multiply(D(4), N), D(2));
        var table = Call("tableMetered", Call("compress", L, R), bound, Add(bound, One));
        return Equal(Metered, Call("pair", Call("getD", Call("fst", table), Zero, Zero), Call("snd", table)));
    }

    private static Formula TableInvariant()
    {
        var value = Call("getD", Call("table", I, M, K), Subtract(P, Subtract(Add(M, One), K)), Zero);
        var allowed = All("v", V, Then(Member(Y, S), Less(P, LeftOf(Y))));
        var score = Call("score", I, P, S);
        return And(All("D", Vertices, Then(allowed, LeqOf(score, value))),
            Some("D", Vertices, And(allowed, Equal(score, value))));
    }
}
