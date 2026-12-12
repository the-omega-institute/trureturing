using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.LadderCut;

internal sealed class BipartiteLadderRowsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderRows.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A columnwise color change identifies the physical circular and Möbius seams with the bipartition-labeled graph and carries literal cut faces across the relabeling.",
        H("Physical rows and seam relabeling"),
        Blocks(
            Node("allowed", "Allowed", "Allowed seam parity", DescribeRole.Definition,
                "The circular seam requires even n. The Möbius seam requires odd n."),
            Node("row-graph", "rowGraph", "Physical ladder graph", DescribeRole.Definition,
                "A rung exchanges rows in one column. Successive columns are joined along the same row except at the Möbius seam, which exchanges rows across the wrap."),
            Node("row-graph-iso", "rowGraphIso", "Graph isomorphism for both allowed seams", DescribeRole.Definition,
                "Use the color as the physical row in even columns and flip it in odd columns. This involution preserves the rung rule. The parity condition makes the color flip along the last rail edge give exactly the physical seam rule."),
            Node("map-cut-face", "map_mem_tripleCut_iff", "Relabeling preserves literal cut faces", DescribeRole.Theorem,
                "A graph isomorphism maps each deleted triple bijectively to a deleted triple, and its restriction is an isomorphism of the induced survivor graphs. The inverse preserves the same disconnectedness and inclusion conditions."),
            Node("source-cut", "sourceCut", "Cut complex in the paper's row labels", DescribeRole.Definition,
                "At n ≥ 5 this is the literal deletion complex of the physical row graph. The graph isomorphism uses the additional seam parity condition."))));

    private static DocumentBlock Node(string id, string declaration, string title,
        DescribeRole role, string text) => Describe.Lean(
            DescribeId.Create("ladder-rows-" + id), DeclarationHandle.Create(Owner + declaration), H(title),
            role == DescribeRole.Theorem
                ? StatementSource.FromAuthor(Disp(MappedFace()))
                : StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))), role);

    private static Formula MappedFace()
    {
        var vertex = Call("Vertex", F.Id("n"));
        var graph = Call("SimpleGraph", vertex);
        var original = Call("mem", F.Id("s"), Call("tripleCut", F.Id("G")));
        var mappedFace = Call("map", Call("embedding", F.Id("e")), F.Id("s"));
        var mapped = Call("mem", mappedFace, Call("tripleCut", F.Id("H")));
        return All("n", F.Id("Nat"), All("G", graph, All("H", graph,
            All("e", Call("GraphIso", F.Id("G"), F.Id("H")), All("s", Call("Finset", vertex),
                new Formula.Logic(mapped, FormulaLogicOperator.Iff, original))))));
    }

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);
}
