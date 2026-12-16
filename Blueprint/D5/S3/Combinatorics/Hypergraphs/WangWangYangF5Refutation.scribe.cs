using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hypergraphs;

internal sealed class WangWangYangF5RefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hypergraphs/WangWangYangF5Refutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/SetFamilies/wangwangyang2026generalizedtriangle");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The two-color maximum at fixed support gives a five-vertex counterexample to Wang, Wang, and Yang's bound.",
        H("The fixed-support maximum for two F5-free color layers"),
        Blocks(
            Node("copy", "Copies of F5 in exactly two colors", "HasTwoColoredF5", CopyStatement(),
                "The finite types Fin n and Fin p index vertices and colors. Each layer is a KHypergraph with a finite set of three-element edges. Embedding denotes an injective vertex map. The notation edge(a, b, c) denotes the finite set of the three listed vertices, and map applies the embedding to that set. The three pattern edges correspond to abc, abd, cde. DistinctCount(i, j, k) is the cardinality of the set of selected colors. The same triple can occur in different layers.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("unused", "Edges unused by support copies", "unusedEdges", UnusedStatement(),
                "OccursInF5(e, U) holds when an embedding of the five pattern vertices maps all three pattern edges into the edge set of U and e equals one of those three image edges. The filter keeps precisely the edges of U for which this fails.",
                DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("maximum", "Exact maximum for a fixed support", "fixedSupportMaximum", MaximumStatement(),
                "FeasibleTotals(U) is the set of natural numbers m for which there exist two layers on the same vertices whose edge sets have union equal to edges(U), which have no exactly-two-color F5, and whose edge counts sum to m. IsGreatest asserts both membership in that set and an upper bound on every element. This holds for every support U, including the empty support. If a support copy has a doubled edge, choose available colors on its other two edges. If those colors agree, choose the opposite color on the doubled edge. Otherwise choose either color there. The resulting exactly-two-color copy forces the overlap to lie among the unused edges. The total is the cardinality of the union plus that of the overlap. The pair with all of U in layer 0 and just the unused edges in layer 1 attains the bound. Every exactly-two-color copy would have to use a layer 1 edge in a support copy, contradicting its unusedness.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("claim", "The published conjecture", "claim", Iff(F.Id("claim"), ClaimBody()),
                "The Electronic Journal of Combinatorics, Section 5, page 22, Conjecture 23, is Conjecture 5.2 in arXiv v2. The vertex count n is positive and the layer count p is at least two. The sum counts each selected triple once per layer containing it. The two terms are the binomial coefficient and p times the product of the three displayed floors. Natural-number division by three implements those floors.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("result", "The repeated star refutes the conjecture", "result", new Formula.Not(Paren(ClaimBody())),
                "Take U to be the six triples containing 0 on Fin 5. Every vertex occurs. An embedded F5 would have three edges containing 0. Injectivity would give 0 a single preimage in all three pattern edges, whose intersection is empty. Thus every edge of the star is unused. The attaining pair repeats the star and contributes twelve edge copies, exceeding both the binomial bound of ten and the floor-product bound of eight. The version restricted to sufficiently large n remains unresolved in the sources inspected.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Source),
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("wang-wang-yang-2026-two-colored-f5"), ResolutionKind.Refuted)))));

    private static DocumentBlock Node(string id, string title, string declaration, Formula statement,
        string prose, DescribeRole role, AssessedProvenance provenance,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create("wang-wang-yang-f5-" + id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.FromAuthor(Disp(statement)), provenance,
            Blocks(Paragraph(Text(prose))), role, resolution);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula Paren(Formula a) => Seq(Open, a, Close);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Ex(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula Eq(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Iff(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Iff, Paren(b));
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(Paren(a), FormulaLogicOperator.Implies, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula FloorThird(Formula a) => new Formula.Floor(new Formula.Fraction(a, D(3)));
    private static Formula Layer(Formula color) => new Formula.Subscript(F.Id("H"), color);
    private static Formula Support(Formula n) => Call("KHypergraph", D(3), Call("Fin", n));
    private static Formula Family(Formula n, Formula p) =>
        new Formula.TypeArrow(Call("Fin", p), Support(n));
    private static Formula Nats => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Mem(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.MemberOf, b);

    private static Formula CopyStatement()
    {
        var n = F.Id("n");
        var p = F.Id("p");
        var color = Call("Fin", p);
        var i = F.Id("i");
        var j = F.Id("j");
        var k = F.Id("k");
        Formula Edge(Formula layer, byte a, byte b, byte c) => Mem(
            Call("map", F.Id("f"), Call("edge", D(a), D(b), D(c))), Call("edges", Layer(layer)));
        var conditions = And(Eq(Call("DistinctCount", i, j, k), D(2)),
            And(Edge(i, 0, 1, 2), And(Edge(j, 0, 1, 3), Edge(k, 2, 3, 4))));
        var vertices = Call("Embedding", Call("Fin", D(5)), Call("Fin", n));
        return All("n", Nats, All("p", Nats, All("H", Family(n, p),
            Iff(Call("HasTwoColoredF5", F.Id("H")),
                Ex("f", vertices, Ex("i", color, Ex("j", color, Ex("k", color, conditions))))))));
    }

    private static Formula UnusedStatement()
    {
        var n = F.Id("n");
        var u = F.Id("U");
        var e = F.Id("e");
        return All("n", Nats, All("U", Support(n), All("e", Call("Finset", Call("Fin", n)),
            Iff(Mem(e, Call("unusedEdges", u)), And(Mem(e, Call("edges", u)),
                new Formula.Not(Call("OccursInF5", e, u)))))));
    }

    private static Formula MaximumStatement()
    {
        var n = F.Id("n");
        var u = F.Id("U");
        var maximum = new Formula.Binary(new Formula.Absolute(Call("edges", u)),
            FormulaBinaryOperator.Add, new Formula.Absolute(Call("unusedEdges", u)));
        return All("n", Nats, All("U", Support(n), Call("IsGreatest", Call("FeasibleTotals", u), maximum)));
    }

    private static Formula ClaimBody()
    {
        var n = F.Id("n");
        var p = F.Id("p");
        var i = F.Id("i");
        var total = Seq(new Formula.Subscript(Sum, Seq(i, Sp, InMacro, Sp, Call("Fin", p))),
            Sp, new Formula.Absolute(Call("edges", Layer(i))));
        var product = Seq(p, Sp, Times, Sp, FloorThird(n), Sp, Times, Sp,
            FloorThird(new Formula.Binary(n, FormulaBinaryOperator.Add, D(1))), Sp, Times, Sp,
            FloorThird(new Formula.Binary(n, FormulaBinaryOperator.Add, D(2))));
        return All("n", Nats, All("p", Nats, All("H", Family(n, p),
            Imp(new Formula.Relation(D(0), FormulaRelationOperator.LessThan, n),
                Imp(Le(D(2), p), Imp(new Formula.Not(Call("HasTwoColoredF5", F.Id("H"))),
                    Le(total, Call("max", Call("choose", n, D(3)), product))))))));
    }
}
