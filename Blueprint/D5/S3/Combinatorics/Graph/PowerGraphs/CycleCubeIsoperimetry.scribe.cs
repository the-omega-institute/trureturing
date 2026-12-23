using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.PowerGraphs;

internal sealed class CycleCubeIsoperimetryDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/PowerGraphs/CycleCubeIsoperimetry.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/AdjacencyProduct/vasilev2026cyclepowers");

    public DocumentDefinition Create()
    {
        var m = F.Id("m");
        var k = F.Id("k");
        var u = F.Id("U");
        var x = F.Id("x");
        var n = Add(m, D(8));
        var vertices = Call("Fin", n);
        var subsets = Call("Finset", vertices);
        var size = Call("card", u);
        var edges = Call("edgeCount", u);
        var cube = new Formula.Power(new Formula.Subscript(F.Id("C"), n), D(3));
        var interval = Call("IsInterval", u);
        var transversal = Call("IsAntipodalTransversal", u);
        var transversalBody = And(Eq(m, D(0)), All(x, vertices,
            IffOf(Rel(x, FormulaRelationOperator.MemberOf, u),
                new Formula.Not(Rel(Add(x, D(4)), FormulaRelationOperator.MemberOf, u)))));
        var classification = All(m, Naturals(), All(u, subsets,
            Implies(AtMost(D(4), size), Implies(AtMost(size, Sub(n, D(4))),
                And(AtMost(edges, Bound(size)), IffOf(Eq(edges, Bound(size)),
                    Or(And(Rel(D(0), FormulaRelationOperator.LessThan, m), interval), transversal)))))));
        var attainment = All(m, Naturals(), All(k, Naturals(),
            Implies(AtMost(D(4), k), Implies(AtMost(k, Sub(n, D(4))),
                ExistsIn(u, subsets, And(Eq(size, k), Eq(edges, Bound(k))))))));

        return DocumentDefinition.Create(ScribeNode.Create(
            "The exact induced edge maximum and equality cases in the interior size range of a cycle cube.",
            H("Edge isoperimetry in the cube of a cycle"),
            Blocks(
                Paragraph(DefinitionDsl.Text(
                    "Vasilev asks for all maximizers after Theorem 1 on printed page 79. "
                    + "The restriction here fixes the power at three and the size range at 4 ≤ k ≤ n−4 with n ≥ 8.")),
                Node("edgeCount", "Induced edge count",
                    All(m, Naturals(), All(u, subsets, Eq(edges, Call("card", Call("edges", Call("induce", cube, u)))))),
                    DescribeRole.Definition,
                    "The cube joins distinct vertices at shortest-walk distance at most three. Edges are undirected."),
                Node("IsAntipodalTransversal", "Antipodal transversal",
                    All(m, Naturals(), All(u, subsets, IffOf(transversal, transversalBody))),
                    DescribeRole.Definition,
                    "At length eight, adding four gives the other vertex of each antipodal pair."),
                Node("classification", "Uniform bound and equality cases", classification, DescribeRole.Theorem,
                    "Unique forward starts of steps one through three give the induced edge count. "
                    + "For the cyclic membership word, let b count the transitions 01, T the runs of length at least three, "
                    + "and L the boundaries between runs both of length at least two. "
                    + "Splitting counts according to the next or previous bit gives 3k−e(U) = 2b+T+L. "
                    + "One rise gives an interval with deficit six, two rises force deficit at least seven, "
                    + "and three rises at deficit six force length eight. Four or more rises force deficit at least eight. "
                    + "On eight vertices the only nonedges are antipodal pairs, so a four-set attains six edges exactly "
                    + "when it chooses one vertex from each antipodal pair.",
                    new OpenProblemResolutionClaim(
                        ProblemSlugRef.Create("vasilev-2026-cycle-cube-interior-maximizers"),
                        ResolutionKind.Proved, [DeclarationHandle.Create(Owner + "attains_bound")])),
                Node("attains_bound", "Attainment at every admissible size", attainment, DescribeRole.Theorem,
                    "The interval with vertices 0 through k−1 attains the bound, including at length eight.")),
            [
                DocumentEdge.Dependency.Create(
                    GidRef.Create("D5/S3/Combinatorics/Graph/PowerGraphs/CycleSquareIsoperimetry")),
                DocumentEdge.Dependency.Create(
                    GidRef.Create("D5/S3/Combinatorics/Graph/Walks/MatchingCliqueCycle")),
                DocumentEdge.Dependency.Create(
                    GidRef.Create("D5/S3/Combinatorics/Graph/ZeroForcing/GridPowerZeroForcingRefutation"))
            ]));
    }

    private static DocumentBlock Node(string name, string title, Formula statement, DescribeRole role,
        string prose, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create("cycle-cube-" + name.Replace('_', '-').ToLowerInvariant()),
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
    private static Formula Bound(Formula k) => Sub(new Formula.Binary(D(3), FormulaBinaryOperator.Multiply, k), D(6));
    private static Formula Eq(Formula a, Formula b) => Rel(a, FormulaRelationOperator.Equal, b);
    private static Formula AtMost(Formula a, Formula b) => Rel(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Rel(Formula a, FormulaRelationOperator op, Formula b) => new Formula.Relation(a, op, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Or(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Or, b);
    private static Formula Implies(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula IffOf(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Iff, b);
}
