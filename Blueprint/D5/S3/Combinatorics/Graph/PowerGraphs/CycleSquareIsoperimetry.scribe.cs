using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.PowerGraphs;

internal sealed class CycleSquareIsoperimetryDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/PowerGraphs/CycleSquareIsoperimetry.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/AdjacencyProduct/vasilev2026cyclepowers");

    public DocumentDefinition Create()
    {
        var m = F.Id("m");
        var k = F.Id("k");
        var u = F.Id("U");
        var a = F.Id("a");
        var i = F.Id("i");
        var x = F.Id("x");
        var y = F.Id("y");
        var n = Add(m, D(6));
        var vertices = Call("Fin", n);
        var subsets = Call("Finset", vertices);
        var size = Call("card", u);
        var edges = Call("edgeCount", u);
        var cycle = new Formula.Subscript(F.Id("C"), n);
        var square = new Formula.Power(cycle, D(2));
        var interval = Call("IsInterval", u);
        var omittedPair = Call("IsOmittedPair", u);
        var alternatingTriple = Call("IsAlternatingTriple", u);
        var complement = new Formula.Power(u, F.Id("c"));
        var intervalBody = ExistsIn(a, vertices, All(i, vertices,
            IffOf(Rel(Add(a, i), FormulaRelationOperator.MemberOf, u),
                Rel(Call("val", i), FormulaRelationOperator.LessThan, size))));
        var omittedPairBody = And(Eq(size, Sub(n, D(2))),
            ExistsIn(x, vertices, ExistsIn(y, vertices,
                And(Eq(complement, new Formula.SetLiteral([x, y])),
                    Eq(Call("edist", cycle, x, y), D(2))))));
        var alternatingBody = And(Eq(n, D(6)), And(Eq(size, D(3)),
            ExistsIn(a, vertices, Eq(u, new Formula.SetLiteral([a, Add(a, D(2)), Add(a, D(4))])))));
        var classification = All(m, Naturals(), All(u, subsets,
            Implies(AtLeastThree(size), Implies(AtMost(size, Sub(n, D(2))),
                And(AtMost(edges, Bound(size)),
                    IffOf(Eq(edges, Bound(size)), Or(interval, Or(omittedPair, alternatingTriple))))))));
        var attainment = All(m, Naturals(), All(k, Naturals(),
            Implies(AtLeastThree(k), Implies(AtMost(k, Sub(n, D(2))),
                ExistsIn(u, subsets, And(Eq(size, k), Eq(edges, Bound(k))))))));

        return DocumentDefinition.Create(ScribeNode.Create(
            "The maximum induced edge count and all its equality cases in the interior size range of a cycle square.",
            H("Edge isoperimetry in the square of a cycle"),
            Blocks(
                Paragraph(DefinitionDsl.Text(
                    "Vasilev asks for all maximizers after Theorem 1 on printed page 79. "
                    + "Here the power is two, the length n is m+6, and the subset size k satisfies 3 ≤ k ≤ n−2. "
                    + "The classification at other powers and outside this size range remains outside the result.")),
                Node("edgeCount", "Induced edge count",
                    All(m, Naturals(), All(u, subsets, Eq(edges, Call("card", Call("edges", Call("induce", square, u)))))),
                    DescribeRole.Definition, "The cycle square joins two distinct vertices at shortest-walk distance at most two. The count uses the undirected edge set of the induced subgraph."),
                Node("IsInterval", "Cyclic interval", All(m, Naturals(), All(u, subsets, IffOf(interval, intervalBody))),
                    DescribeRole.Definition, "The representatives of the offsets start at zero. Addition in the vertex type wraps around the cycle."),
                Node("IsOmittedPair", "Complement of a distance-two pair",
                    All(m, Naturals(), All(u, subsets, IffOf(omittedPair, omittedPairBody))),
                    DescribeRole.Definition, "The distance is measured in the base cycle. The subset omits exactly those two vertices."),
                Node("IsAlternatingTriple", "Alternating triple of a six-cycle",
                    All(m, Naturals(), All(u, subsets, IffOf(alternatingTriple, alternatingBody))),
                    DescribeRole.Definition, "The two possible sets are the two parity classes of the six-cycle."),
                Node("classification", "Uniform bound and equality cases", classification, DescribeRole.Theorem,
                    "The distance-two test uses MatchingCliqueCycle.cycle_distance, which gives the shorter cyclic separation as the graph distance. "
                    + "Connectedness identifies this distance with the finite extended distance. "
                    + "Every undirected edge of the square has exactly one forward start with step one or two. "
                    + "Writing N(w) for the number of cyclic occurrences of the binary word w, this gives "
                    + "the deficit 2k−e(U) = N(01)+N(001)+N(011). The size hypotheses force the deficit "
                    + "to be at least three. At deficit three, a single 01 gives one consecutive run, "
                    + "two 01s give the two omitted vertices two steps apart, and three 01s force strict "
                    + "alternation on six vertices. Each listed family has deficit three.",
                    new OpenProblemResolutionClaim(
                        ProblemSlugRef.Create("vasilev-2026-cycle-square-interior-maximizers"),
                        ResolutionKind.Proved, [DeclarationHandle.Create(Owner + "attains_bound")])),
                Node("attains_bound", "Attainment for every admissible size", attainment, DescribeRole.Theorem,
                    "The interval with vertices 0 through k−1 has cardinality k and attains the bound.")),
            [DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Combinatorics/Graph/Walks/MatchingCliqueCycle"))]));
    }

    private static DocumentBlock Node(string name, string title, Formula statement, DescribeRole role,
        string prose, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create("cycle-square-" + name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Owner + name), H(title), StatementSource.FromAuthor(Disp(statement)),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(DefinitionDsl.Text(prose))), role, resolution);

    private static Formula Naturals() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula All(Formula variable, Formula type, Formula body) =>
        Seq(Forall, Sp, variable, Sp, Colon, Sp, type, Comma, Sp, Open, body, Close);
    private static Formula ExistsIn(Formula variable, Formula type, Formula body) =>
        Seq(Exists, Sp, variable, Sp, Colon, Sp, type, Comma, Sp, Open, body, Close);
    private static Formula Add(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Sub(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula Bound(Formula k) => Sub(new Formula.Binary(D(2), FormulaBinaryOperator.Multiply, k), D(3));
    private static Formula Eq(Formula a, Formula b) => Rel(a, FormulaRelationOperator.Equal, b);
    private static Formula AtLeastThree(Formula n) => AtMost(D(3), n);
    private static Formula AtMost(Formula a, Formula b) => Rel(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Rel(Formula a, FormulaRelationOperator op, Formula b) => new Formula.Relation(a, op, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Or(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Or, b);
    private static Formula Implies(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula IffOf(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Iff, b);
}
