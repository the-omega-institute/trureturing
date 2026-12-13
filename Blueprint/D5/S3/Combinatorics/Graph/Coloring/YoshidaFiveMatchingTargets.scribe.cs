using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring;

internal sealed class YoshidaFiveMatchingTargetsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Coloring/YoshidaFiveMatchingTargets.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphInvariants/yoshida2026targetramsey");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Among isolate-free six-edge graphs that contain a five-edge matching, the order determines both Ramsey numbers.",
        H("The six-edge targets containing a five-edge matching"),
        Blocks(
            Entry("classification", "fiveMatching_classification", "The three isomorphism types",
                Or(Iso("pathFourThreeEdges"),
                    Or(Iso("pathThreeFourEdges"), Call("Isomorphic", F.Id("G"), Call("matchingGraph", D(6))))),
                "Fix five disjoint edges and consider the sixth edge. It meets zero, one, or two of the " +
                "five matched pairs. It cannot join two ends of the same pair, because the graph is " +
                "simple and that edge is already in the matching. The sixth edge therefore creates, " +
                "respectively, a new pair, a three-vertex path, or a four-vertex path. The absence of " +
                "isolated vertices makes the resulting six-edge copy span the graph."),
            Entry("exact-by-order", "fiveMatching_exact_by_order", "Exact values by target order",
                And(Eq(Call("R", F.Id("G")), Call("TR", F.Id("G"))),
                    Or(Value(10, 14), Or(Value(11, 15), Value(12, 17)))),
                "Graph isomorphism preserves ordinary copies and transports the terminal isomorphism " +
                "of any Ramsey chain. The three types have orders ten, eleven, and twelve. Their least " +
                "positive ordinary and chain forcing orders yield the stated values."))));

    private static DocumentBlock Entry(string id, string declaration, string title, Formula conclusion,
        string proof) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.FromAuthor(Disp(new Formula.Logic(
                And(Call("IsolateFree", F.Id("G")),
                    And(Eq(Call("edgeCount", F.Id("G")), D(6)),
                        Call("IsContained", Call("matchingGraph", D(5)), F.Id("G")))),
                FormulaLogicOperator.Implies, conclusion))),
            AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text("Let G be a finite simple graph.")), Paragraph(Text(proof))),
            DescribeRole.Theorem);

    private static Formula Iso(string name) => Call("Isomorphic", F.Id("G"), F.Id(name));
    private static Formula Value(byte order, byte value) =>
        And(Eq(Call("vertexCount", F.Id("G")), Number(order)), Eq(Call("R", F.Id("G")), Number(value)));
    private static Formula Number(byte n) => Seq(D((byte)(n / 10)), D((byte)(n % 10)));
    private static Formula Eq(Formula a, Formula b,
        FormulaRelationOperator op = FormulaRelationOperator.Equal) => new Formula.Relation(a, op, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Or(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Or, b);
    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
}
