using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.RotationAvoidance;

internal sealed class ArcherPositionCutoffsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/RotationAvoidance/ArcherPositionCutoffs.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Coloring labels by their position block gives exact tests for one-line decreasing patterns of lengths three and four.",
        H("Successor cutoffs for two increasing position blocks"),
        Blocks(
            Node("ordinary-edge", "Ordinary edges in label order", "OrdinaryEdge",
                "An ordinary edge joins a smaller label to a larger label of the same color, with no intervening label of that color.", DescribeRole.Definition),
            Node("long-internal-run", "A long internal run of one color", "HasLongInternalRun",
                "In increasing label order, a run is long and internal when it contains at least two labels and is bounded on each side by a label of the opposite color.", DescribeRole.Definition),
            Node("ordinary-edge-inversion", "Inverted ordinary edges and internal runs", "ordinaryEdge_inversion_iff_longInternalRun",
                "Two ordinary edges with increasing source labels and decreasing destination labels exist exactly when there is a long internal run. The two ends of the outer edge bound the run, and its first two labels give the inner edge.", DescribeRole.Theorem),
            Node("position-color", "Coloring labels by their blocks", "positionColor",
                "A label is colored true if its position is strictly before the cut and false if its position is at or after the cut.", DescribeRole.Definition),
            Node("ordinary-edge-adjacency", "Ordinary edges are adjacent within a block", "ordinaryEdge_position_iff",
                "Suppose the two position blocks of a permutation word are each strictly increasing. The labels at positions i and j form an ordinary edge exactly when j is one position after i and both labels have the same color.", DescribeRole.Theorem),
            Node("ordinary-edge-successor", "An ordinary edge gives a cyclic successor", "ordinaryEdge_position_successor",
                "In a nonempty permutation word increasing within each position block, the destination of an ordinary edge is the cyclic successor of its source. The edge joins adjacent positions within one block.", DescribeRole.Theorem),
            Node("ordinary-successor-inversion", "Detecting an inverted ordinary successor pair", "successorEdge_inversion_iff_longInternalRun",
                "In a nonempty permutation word increasing within each position block, an inverted pair of ordinary successor edges exists exactly when the color string in label order has a long internal run. The pair has increasing source labels and decreasing successors.", DescribeRole.Theorem),
            Node("position-color-crosses", "A right-block label below a left-block label", "PositionColorCrosses",
                "The crossing condition holds if a false label is smaller than some true label. Under the position coloring this puts a right-block label before a left-block label in increasing label order.", DescribeRole.Definition),
            Node("position-block-cutoffs", "Exact cutoffs for decreasing triples and quadruples", "positionBlock_successor_cutoffs",
                "Let a nonempty permutation word begin at zero and be strictly increasing within each position block. "
                + "Its successor permutation has a one-line decreasing triple exactly when there is a long internal run, or when the maximum label lies in the right block and a right-block label is smaller than a left-block label. "
                + "It has a decreasing quadruple exactly when there is a long internal run and the maximum label lies in the right block. The same criteria cover a singleton word and cuts with an empty block.", DescribeRole.Theorem)
        ), []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
