using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class ThresholdElevenAxisRowsDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "ThresholdElevenAxisRows";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Threshold exchanges exclude a two-axis intersection gain at the eleven-axis boundary.",
        H("An eleven-axis threshold obstruction"),
        Blocks(
            Describe.Lean(DescribeId.Create("eleven-axis-two-gained-axes-excluded"),
                DeclarationHandle.Create(Module + ".eleven_axis_two_gained_axes_excluded"),
                H("Two gained intersection axes at radius three"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take eleven axes and radius three. List all minimal winners of the same natural-weight threshold in one nonempty order with at most two membership changes per axis. Suppose every minimal-winner pair costs at least fourteen. Two odd-sized minimal winning anchors cover the axes and intersect in one axis. Two further minimal winners of size four cannot have an intersection consisting of the common anchor axis and two other distinct axes.")),
                    Paragraph(Text("Compare the placements of the two gained axes. If they split across the anchors, a weight exchange in the appropriate anchor supplies a third row in the two-change comparison. If they lie in one anchor, direct exchanges or the corresponding replacement lead to the same order obstruction. The global lower bound forces the replacements to keep the necessary intersection axes."))), DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdCoveringTwoGain")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdComplementRows")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdPairCarriers")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalRowFiber")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalThresholdObstruction"))
        ]));
}
