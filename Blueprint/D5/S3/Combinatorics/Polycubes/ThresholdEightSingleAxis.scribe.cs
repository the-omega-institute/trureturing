using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class ThresholdEightSingleAxisDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "ThresholdEightSingleAxis";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Threshold exchanges rule out the remaining tied pairs with a single shared anchor axis.",
        H("Covering anchors with one common axis"),
        Blocks(
            Describe.Lean(DescribeId.Create("wide-pair-single-common-axis-excluded"),
                DeclarationHandle.Create(Module + ".wide_pair_single_common_axis_excluded"),
                H("Opposite-parity minima with one common anchor axis"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("List all minimal winners for natural weights and quota in one nonempty order with at most two membership changes per axis. Let r be positive and k equal r + 8. Two minimal winning anchors cover the axes and intersect in one axis. Every pair of minimal winners has cost at least k + r. Two further minimal winners share the common anchor axis and one other axis. If their sizes are both at least four and sum to ten, their equal row-size parity cannot be opposite to both anchors.")),
                    Paragraph(Text("When both witness rows have private axes on both anchor sides, exchange a private axis from the side containing the shared witness axes. One crossed row wins by conservation of the weight sums. The pair-cost bound forces its minimal winner to keep the inserted axis and both shared axes. When the private parts lie on one side, two winning replacements supply distinct inserted axes, or a replacement using an unused axis of the opposite anchor gives the third incomparable row."))), DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdCoveringExchanges")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdComplementRows")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdPairCarriers")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalRowFiber")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalThresholdObstruction"))
        ]));
}
