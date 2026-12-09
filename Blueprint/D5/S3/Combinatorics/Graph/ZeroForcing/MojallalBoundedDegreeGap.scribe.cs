using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.ZeroForcing;

internal sealed class MojallalBoundedDegreeGapDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/ZeroForcing/MojallalBoundedDegreeGap.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/mojallal2026two");
    private static readonly Formula Real = Seq(Mathbb, Grp(F.Id("R")));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The forcing–packing gap is unbounded on connected graphs of degree at most fifteen with equal ordinary and fractional zero forcing.",
        H("Mojallal’s Question 6.2 with bounded degree"),
        Blocks(
            Node("bounded-vertices", "Vertex", "Fourteen vertices per gadget",
                "Each index carries the eleven-vertex seed, an apex and two private leaves.", DescribeRole.Definition),
            Node("bounded-connector-path", "connectorPath", "Path of connectors",
                "Two indices are adjacent exactly when their natural-number labels are consecutive.", DescribeRole.Definition),
            Node("bounded-graph", "graph", "The graph family",
                "At each index put the seed from Figure 2, join its eleven vertices to the apex and attach two private leaves there. Use the connector path to join the apices.", DescribeRole.Definition),
            Node("bounded-parameter-values", "graph_values", "Exact packing and forcing values",
                "Corollary 4.6 gives the seed packing number one and both seed forcing numbers two. The family proof verifies those seed values using an exhaustive containment check over the eleven-bit masks, a two-vertex transversal and four half-weight fort inequalities. The apex and leaf pair increase each parameter by one. Disjoint copies multiply the gadget values by the number of indices, as in Lemma 2.2. The private-leaf argument shows that adding the path between the apices preserves all three values."),
            Node("bounded-graph-connected", "graph_connected", "Connectedness for positive size",
                "When the number of indices is positive, every apex is reachable along the path from index zero. Every other vertex is adjacent to its own apex."),
            Node("bounded-degree", "graph_degree_le", "Degree at most fifteen",
                "A vertex has at most thirteen neighbors within its gadget and at most two neighboring apices on the path."),
            Describe.Lean(DescribeId.Create("mojallal-question-62-bounded-degree"),
                DeclarationHandle.Create(Owner + "unbounded_connected_degree_le_fifteen_zeroForcing_sub_fortPacking"),
                H("Unbounded gap with a fixed degree bound"), StatementSource.FromAuthor(Disp(Endpoint())),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For a real bound B, choose a natural n greater than B and take k equal to n plus one. The same finite simple graph supplies connectedness, the degree bound, equality of fractional and ordinary zero forcing, and a strict real gap of k. The witnesses f, d and a supply finiteness, decidable vertex equality and decidable adjacency. A minimum ordinary fort transversal also yields a fractional cover attaining the common value by taking its indicator. Theorem 5.2 treats disconnected unions, and Question 6.2 asks about connected graphs."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("mojallal-2026-q62-connected-zero-forcing-gap"),
                    ResolutionKind.Proved))),
        []));

    private static DocumentBlock Node(string id, string name, string title, string prose,
        DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role);

    private static Formula Endpoint()
    {
        var v = F.Id("V");
        var g = F.Id("G");
        var finite = F.Id("f");
        var equality = F.Id("d");
        var adjacency = F.Id("a");
        var z = AsReal(Call("Z", g));
        var packing = AsReal(Call("ft", g, finite, equality, adjacency));
        var gap = new Formula.Binary(z, FormulaBinaryOperator.Subtract, packing);
        var degree = All("x", v, new Formula.Relation(Call("degree", g, F.Id("x")),
            FormulaRelationOperator.LessThanOrEqual, F.D(1, 5)));
        var equalForcing = new Formula.Relation(Call("Zstar", g, finite, equality, adjacency),
            FormulaRelationOperator.Equal, z);
        var strictGap = new Formula.Relation(F.Id("B"), FormulaRelationOperator.LessThan, gap);
        var conclusion = And(Call("Connected", g),
            And(Seq(Open, degree, Close), And(equalForcing, strictGap)));
        return All("B", Real, Exists("V", F.Id("Type"),
            Exists("f", Call("Fintype", v), Exists("d", Call("DecidableEq", v),
                Exists("G", Call("SimpleGraph", v),
                    Exists("a", Call("DecidableRel", Call("Adj", g)), conclusion))))));
    }

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);
    private static Formula Exists(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), domain, body);
    private static Formula And(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.And, right);
    private static Formula AsReal(Formula value) => Seq(Open, value, Sp, Colon, Sp, Real, Close);
}
