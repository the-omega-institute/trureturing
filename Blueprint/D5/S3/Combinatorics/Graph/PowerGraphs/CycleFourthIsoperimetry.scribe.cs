using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.PowerGraphs;

internal sealed class CycleFourthIsoperimetryDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/PowerGraphs/CycleFourthIsoperimetry.";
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
        var power = new Formula.Power(new Formula.Subscript(F.Id("C"), n), D(4));
        var interval = Call("IsInterval", u);
        var transversal = Call("IsAntipodalTransversal", u);
        var transversalBody = And(Eq(m, D(2)), All(x, vertices,
            IffOf(Rel(x, FormulaRelationOperator.MemberOf, u),
                new Formula.Not(Rel(Add(x, D(5)), FormulaRelationOperator.MemberOf, u)))));
        var classification = All(m, Naturals(), All(u, subsets,
            Implies(AtMost(D(5), size), Implies(AtMost(size, Sub(n, D(5))),
                And(AtMost(edges, Bound(size)), IffOf(Eq(edges, Bound(size)),
                    Or(And(AtMost(D(1, 1), n), interval), transversal)))))));
        var attainment = All(m, Naturals(), All(k, Naturals(),
            Implies(AtMost(D(5), k), Implies(AtMost(k, Sub(n, D(5))),
                ExistsIn(u, subsets, And(Eq(size, k), Eq(edges, Bound(k))))))));
        return DocumentDefinition.Create(ScribeNode.Create(
        "The exact induced-edge maximum and its equality cases in the fourth power of a cycle.",
        H("Edge isoperimetry in the fourth power of a cycle"),
        Blocks(
            Paragraph(Text("Vasilev asks for the classification of maximizers after Theorem 1 on printed page 79. "
                + "Here the power is four, the length is at least ten and both colors occupy at least five vertices.")),
            Node("edgeCount", "Induced edge count",
                All(m, Naturals(), All(u, subsets, Eq(edges, Call("card", Call("edges", Call("induce", power, u)))))), DescribeRole.Definition,
                "The fourth power joins distinct vertices at cycle distance at most four. Edges are counted without orientation."),
            Node("IsAntipodalTransversal", "Antipodal transversal",
                All(m, Naturals(), All(u, subsets, IffOf(transversal, transversalBody))), DescribeRole.Definition,
                "At length ten, the shift by five exchanges the two vertices of each antipodal pair."),
            Node("classification", "The upper bound and equality cases", classification, DescribeRole.Theorem,
                "For each selected vertex, its four preceding positions give four candidates. The selected predecessors "
                + "count induced edges once and the unselected predecessors contribute to the deficit. At lengths at least "
                + "eleven, a noninterval has at least two zero-to-one transitions, so the cyclic certificate forces deficit "
                + "at least eleven. An interval has deficit ten. At length ten, the only nonedges join antipodal pairs, "
                + "so a five-set has ten edges precisely when it meets each antipodal pair once.",
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("vasilev-2026-cycle-fourth-interior-maximizers"),
                    ResolutionKind.Proved, [DeclarationHandle.Create(Owner + "attains_bound")])),
            Node("attains_bound", "Attainment at every admissible size", attainment, DescribeRole.Theorem,
                "The initial interval of the given size attains the bound, including at length ten.")),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Combinatorics/Graph/PowerGraphs/CycleCubeIsoperimetry")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Combinatorics/Graph/PowerGraphs/CycleFourthCertificate")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Combinatorics/Graph/PowerGraphs/CycleSquareIsoperimetry")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Combinatorics/Graph/ZeroForcing/GridPowerZeroForcingRefutation"))
        ]));
    }

    private static DocumentBlock Node(string name, string title, Formula statement, DescribeRole role, string prose,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create("cycle-fourth-" + name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Owner + name), H(title), StatementSource.FromAuthor(Disp(statement)),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), role, resolution);
    private static Formula Naturals() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula All(Formula variable, Formula type, Formula body) =>
        Seq(Forall, Sp, variable, Sp, Colon, Sp, type, Comma, Sp, Open, body, Close);
    private static Formula ExistsIn(Formula variable, Formula type, Formula body) =>
        Seq(Exists, Sp, variable, Sp, Colon, Sp, type, Comma, Sp, Open, body, Close);
    private static Formula Add(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Sub(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula Bound(Formula k) => Sub(new Formula.Binary(D(4), FormulaBinaryOperator.Multiply, k), D(1, 0));
    private static Formula Eq(Formula a, Formula b) => Rel(a, FormulaRelationOperator.Equal, b);
    private static Formula AtMost(Formula a, Formula b) => Rel(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Rel(Formula a, FormulaRelationOperator op, Formula b) => new Formula.Relation(a, op, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Or(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Or, b);
    private static Formula Implies(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula IffOf(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Iff, b);
}
