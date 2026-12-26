using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class ThresholdThirteenAxisRowsDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "ThresholdThirteenAxisRows";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A single common anchor axis rules out the thirteen-axis four-private-axis case.",
        H("The thirteen-axis two-gain case"),
        Blocks(
            Describe.Lean(DescribeId.Create("thirteen-axis-four-private-axes-excluded"),
                DeclarationHandle.Create(Module + ".thirteen_axis_four_private_axes_excluded"),
                H("Two gains at thirteen axes with one common anchor axis"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use a complete nonempty order of minimal natural threshold winners with at most two changes per axis. At r=3 and k=13, two covering minimal winners share one axis. Two further minimal winners have total size ten and intersect in the core and two distinct other axes. One witness has row-size parity opposite to one anchor. Every pair has carrier cost at least sixteen, including pairs that repeat a row. The bound forces each witness to have at least four axes. The sums of the anchor sizes and the witness sizes are both even, so opposite parity extends to both pairs. A size-four witness contradicts the pair-cost bound against the anchors. The two size-five witnesses are excluded by exchanges for split and same-anchor placements."))), DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdCoveringExchanges")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdComplementRows")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdPairCarriers")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalRowFiber"))
        ]));
}
