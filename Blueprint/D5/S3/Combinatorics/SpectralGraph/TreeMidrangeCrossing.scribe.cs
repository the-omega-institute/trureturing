using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph;

internal sealed class TreeMidrangeCrossingDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/SpectralGraph/TreeMidrangeCrossing.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphInvariants/barturenoliveiratrevisan2026midrange");

    public DocumentDefinition Create()
    {
        Formula n = V("n"), p = V("p"), k = V("k"), j = V("j"), t = V("T");
        Formula vertices = V("V"), middle = Subscript(V("V"), D(2)), forest = Subscript(V("F"), D(2));
        Formula theta = V("theta"), kappa = V("kappa"), alpha = V("alpha");
        Formula alpha0 = Subscript(alpha, D(0)), delta = V("delta"), epsilon = V("epsilon");
        Formula hn = Subscript(V("h"), V("n")), hj = Subscript(V("h"), V("j"));
        Formula hcard = Subscript(V("h"), V("card")), threshold = V("N");
        Formula count = Call("card", vertices);
        Formula midrank = Call("ceil", Div(n, D(2)));
        Formula leaves = Call("card", DegreeVertices(vertices, t, 1));
        Formula forestGraph = Call("induce", t, middle);
        Formula matrix = Call("alphaMatrix", t, alpha);
        Formula crossingSet = Call("crossings", t, hn);
        Formula crossing = Call("IsGreatest", crossingSet, alpha0);
        Formula error = new Formula.Absolute(Sub(Sub(D(1), alpha0), Div(D(2), Sub(D(2), Mul(n, theta)))));
        Formula tree = Call("IsTree", t), eligible = Lt(p, k);
        Formula positiveRank = Lt(D(0), j), boundedRank = Le(j, Call("order", forest));
        Formula forestValue = Call("forestEigenvalue", t, j, hj, hcard);
        Formula positiveOrder = Lt(D(0), n);
        Formula rankWitnesses = Seq(Exists, Sp, Typed(hj, positiveRank), Sp, Typed(hcard, boundedRank), Comma);
        Formula graphDefinitions = Seq(Define(n, count), Sp, Define(p, Call("leaves", t)), Sp,
            Define(k, midrank), Sp, Define(j, Sub(k, p)));
        Formula forestDefinitions = Seq(Define(middle, DegreeVertices(vertices, t, 2)), Sp,
            Define(forest, forestGraph));
        Formula spectralDefinitions = Seq(Define(theta, forestValue), Sp, Define(kappa, new Formula.Negate(theta)));
        Formula crossingWitnesses = Seq(Exists, Sp, Typed(hn, positiveOrder), Sp, Typed(alpha0, C("Real")), Comma);
        Formula quantitative = Aligned(
            GraphTelescope(),
            graphDefinitions,
            forestDefinitions,
            Seq(And(tree, And(Le(D(5), n), eligible)), Sp, Rightarrow),
            rankWitnesses,
            spectralDefinitions,
            Seq(And(Lt(D(0), kappa), And(Le(D(9), Mul(n, kappa)), Le(D(5, 4), Mul(n, Pow(kappa, 2))))),
                Sp, Rightarrow),
            Seq(crossingWitnesses, Sp, And(crossing, Le(error, Div(D(5, 4), Mul(Pow(kappa, 3), Pow(n, 2)))))));
        Formula uniform = Aligned(
            Seq(Forall, Sp, Typed(delta, C("Real")), Sp, Typed(epsilon, C("Real")), Comma, Sp,
                And(Lt(D(0), delta), Lt(D(0), epsilon)), Sp, Rightarrow, Sp,
                Exists, Sp, Typed(threshold, C("Nat")), Comma),
            GraphTelescope(),
            graphDefinitions,
            forestDefinitions,
            Seq(And(tree, And(Le(threshold, n), eligible)), Sp, Rightarrow),
            rankWitnesses,
            spectralDefinitions,
            Seq(Le(theta, new Formula.Negate(delta)), Sp, Rightarrow),
            Seq(crossingWitnesses, Sp, And(crossing, Le(error, Div(epsilon, n)))));

        return DocumentDefinition.Create(ScribeNode.Create(
            "The last midrange crossing is located by the adjacency spectrum of the full degree-two forest.",
            H("The first-order law for a tree"), Blocks(
                Node("midrank", "Increasing midrange rank", "midrank",
                    All("n", C("Nat"), Eqn(Call("midrank", n), midrank)),
                    "The rank k is one-based. A symmetric matrix's decreasing zero-based list gives the same eigenvalue at index n minus k. The list counts all multiplicities.",
                    DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
                Node("leaves", "Number of leaves", "leaves",
                    OnGraph(Eqn(Call("leaves", t), leaves)),
                    "A leaf is a vertex of degree one. The deficit j is k minus p.",
                    DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
                Node("forest", "Full induced graph on degree-two vertices", "middleForest",
                    OnGraph(Seq(Define(middle, DegreeVertices(vertices, t, 2)), Sp,
                        Eqn(Call("middleForest", t), forestGraph))),
                    "The vertex set V₂ contains exactly the vertices of degree two. The induced graph keeps each edge between two such vertices. For a tree this induced graph is a forest by inheritance of acyclicity.",
                    DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
                Node("matrix", "Nikiforov matrix", "alphaMatrix",
                    OnGraph(All("alpha", C("Real"),
                        Eqn(matrix, Add(Mul(Sub(D(1), alpha), Call("adjMatrix", t)),
                            Mul(alpha, Call("degMatrix", t)))))),
                    "The adjacency and degree matrices are real. The adjacency entries are zero or one and the degree matrix is diagonal.",
                    DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
                Node("crossing", "Successful parameters", "crossings",
                    Aligned(GraphTelescope(),
                        Seq(Define(n, count), Sp, Define(k, midrank), Sp,
                            Forall, Sp, Typed(hn, positiveOrder), Sp, Typed(alpha, C("Real")), Comma),
                        Iff(Member(alpha, crossingSet), And(
                            Member(alpha, Seq(OpenBracket, Div(D(1), D(2)), Comma, D(1), CloseBracket)),
                            Le(new Formula.Apply(Subscript(V("lambda"), k), [matrix]),
                                Div(Call("trace", matrix), n))))),
                    "For a finite simple graph of positive order, λₖ is the k-th increasing eigenvalue with multiplicity. When T is a tree and n is positive, the trace mean equals α(2−2/n). The adjacency diagonal vanishes and the degree sum is twice the number of edges, which is 2(n−1) for a tree. A greatest element belongs to the full success set and is an upper bound for each member.",
                    DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
                Node("forest-eigenvalue", "Induced adjacency eigenvalue with multiplicity", "forestEigenvalue",
                    Aligned(GraphTelescope(), forestDefinitions,
                        Seq(Forall, Sp, Typed(j, C("Nat")), Sp, Typed(hj, positiveRank), Sp,
                            Typed(hcard, boundedRank), Comma),
                        Eqn(forestValue, new Formula.Apply(Subscript(V("lambda"), j), [Call("adjMatrix", forest)]))),
                    "The value is the j-th increasing eigenvalue, with multiplicity. The decreasing list uses the size of V₂ minus j as its zero-based index.",
                    DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
                Node("quantitative", "Quantitative location of the greatest crossing", "quantitative", quantitative,
                    "For every finite simple tree with the displayed leaf deficit, the degree sum gives at most p−2 vertices of degree at least three. The order of F₂ is the cardinality of V₂. The degree count gives both displayed rank witnesses. The hypothesis n ≥ 5 supplies the positive-order witness for the full crossing set. Put κ=−θ and s=(1−α)/α. The centered matrix divided by α has middle block (2/n)I+sA(F₂). For 0 ≤ s ≤ 1/3 bound a mixed edge by x²/3+3s²y², with x at the outside vertex, and an outside edge by (x²+y²)/3. Summing and using the degrees gives comparison blocks whose outside inertia consists of p negative eigenvalues and all other eigenvalues positive. The two middle comparisons differ from (2/n)I+sA(F₂) by ±6s²I. Counting positive directions supplies both inequalities for the ordered eigenvalue. The parameter 3/(nκ) belongs to the success set, which is closed by continuity. At its smallest s₀, those inequalities and minimality give |2/n−κs₀| ≤ 6s₀². The map s to s/(1+s) does not increase distances on the nonnegative real axis. The map α=1/(1+s) reverses order on the full parameter interval and takes the smallest success to its greatest element α₀.",
                    DescribeRole.Theorem, AssessedProvenance.FromRepo(Source)),
                Node("result", "Uniform first-order law", "result", uniform,
                    "For each fixed positive δ and each positive tolerance ε, a single N works for all finite vertex types and all eligible simple trees of size at least N. The order of F₂ is the cardinality of V₂, and the rank j is valid for each such tree. Under θ ≤ −δ the greatest successful α₀ exists. The quantitative estimate applies once n is at least 5, 9/δ and 54/δ². Its error is bounded by 54/(δ³n²), which is at most ε/n once n is at least 54/(δ³ε). This is Conjecture 7.3.",
                    DescribeRole.Theorem, AssessedProvenance.FromRepo(Source),
                    new OpenProblemResolutionClaim(
                        ProblemSlugRef.Create("barturen-oliveira-trevisan-2026-conjecture-7-3"),
                        ResolutionKind.Proved)))));
    }

    private static DocumentBlock Node(string id, string title, string name, Formula formula,
        string prose, DescribeRole role, AssessedProvenance provenance,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create("tree-midrange-crossing-" + id),
            DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(Disp(formula)), provenance, Blocks(Paragraph(Text(prose))), role,
            openProblemResolutionClaim: resolution);

    private static Formula V(string name) => F.Id(name);
    private static Formula C(string name) => Seq(Operatorname, Grp(V(name)));
    private static Formula Call(string name, params Formula[] args) => new Formula.Apply(C(name), [.. args]);
    private static Formula All(string name, Formula type, Formula body) => new Formula.Bind(
        FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Subscript(Formula value, Formula index) => new Formula.Subscript(value, index);
    private static Formula Typed(Formula value, Formula type) => Seq(Open, value, Sp, Colon, Sp, type, Close);
    private static Formula Instance(Formula type) => Seq(OpenBracket, type, CloseBracket);
    private static Formula Define(Formula name, Formula value) =>
        Seq(C("let"), Sp, name, Sp, Colon, Eq, Sp, value, Comma);
    private static Formula Member(Formula value, Formula set) => Seq(value, Sp, InMacro, Sp, set);
    private static Formula DegreeVertices(Formula vertices, Formula graph, byte degree) =>
        Seq(OpenBrace, Member(V("v"), vertices), Sp, Mid, Sp,
            Eqn(Call("degree", graph, V("v")), D(degree)), CloseBrace);
    private static Formula GraphTelescope() => Seq(
        Forall, Sp, Typed(V("V"), C("Type")), Sp, Instance(Call("Fintype", V("V"))), Sp,
        Instance(Call("DecidableEq", V("V"))), Sp, Typed(V("T"), Call("SimpleGraph", V("V"))), Sp,
        Instance(Call("DecidableRel", Seq(V("T"), Dot, C("Adj")))), Comma);
    private static Formula OnGraph(Formula body) => Seq(GraphTelescope(), Sp, body);
    private static Formula Aligned(params Formula[] rows) =>
        new Formula.Aligned([.. rows.Select(row => Seq(Amp, row))]);
    private static Formula Eqn(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Lt(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Add(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Sub(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula Mul(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);
    private static Formula Div(Formula a, Formula b) => new Formula.Fraction(a, b);
    private static Formula Pow(Formula a, byte b) => new Formula.Power(a, D(b));
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Iff(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Iff, b);
}
