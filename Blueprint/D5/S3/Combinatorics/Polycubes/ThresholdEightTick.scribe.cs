using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class ThresholdEightTickDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "ThresholdEightTick";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The real grouped score determines the exact odd-radius tick through radius plus eight axes.",
        H("Floored ticks through radius plus eight"),
        Blocks(
            Describe.Lean(DescribeId.Create("eight-axis-exclusion"),
                DeclarationHandle.Create(Module + ".eight_axis_exclusion"),
                H("Exclusion of opposite-parity minima through eight extra axes"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use one complete nonempty listing of all minimal winners of a natural-weight threshold with at most two changes per axis. For odd r≥3, k≤r+8, and a global pair-cost lower bound, there are no two minimal-winner pairs, each internally of one row-size parity and of opposite parities to each other, that both attain the bound."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("threshold-equal-floored-tick-through-eight"),
                DeclarationHandle.Create(Module + ".threshold_equal_floored_tick_through_eight"),
                H("Equal floored ticks through radius plus eight"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Give the axes natural weights and quota and list all minimal winners in one complete nonempty order with at most two membership changes per axis. If r is odd and at least three, k is at most r + 8, and D is a natural distance, the real grouped score has a greatest value s. The grouped tick is the floor of (2(r + 1)D − kr + s) / 2 converted by Int.toNat.")),
                    Paragraph(Text("A two-unit loss forces global minima in the two row-size parities. Reduce to nested unions by crossing the witness pairs. An unused axis leaves the previous width. For covering anchors the carrier count gives separate cases for singleton private parts, three common axes, one common axis, and the eleven-axis case at r = 3 with two gained axes. Weight exchanges and the two-change order exclude the corresponding ties.")),
                    Paragraph(Text("For a wall-free rectangle, use the absolute margin gaps and the natural quota given by the Int.toNat conversion of floor((2D − base capacity + total weight + 1) / 2). The positive aligned sign selects the larger margin and selects the right margin at a tie. With a nonempty feasible sign family and D at least the number k of bilateral axes, the minimal winners give an inclusion cover. Use one complete nonempty two-change listing of these winners. If width r + 1 has an attainable tick at D, the rectangle tick identity makes the grouped value the least attainable tick."))), DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdSevenTick")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdSevenCommonAxes")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdEightSingleAxis")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdElevenAxisRows")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdExtendedTick")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdPairOptima")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdRelaxedTick")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "GroupedFillTick"))
        ]));
}
