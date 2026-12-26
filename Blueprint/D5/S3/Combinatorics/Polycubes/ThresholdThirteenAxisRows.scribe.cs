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
            Paragraph(Text("The private thirteen_split_gains assumes two covering anchors with singleton core, two five-axis witnesses with the core and two gains in their intersection, and one gain on each side. The smaller anchor has six axes and every pair cost is at least sixteen. The six-axis anchor must contain a private axis from each witness. Compare the gain weights and replace the lighter gain by the heavier one in the appropriate anchor. The pair bound forces a minimal winning subset of the replacement to retain the core. Comparison with the witnesses in the six-axis replacement case, and exclusion of their private axes in the other replacement case, make three rows incomparable in the order between the anchors.")),
            Paragraph(Text("The private thirteen_same_side_gains assumes two five-axis witnesses, both gains in one even-sized anchor, an opposite anchor of size at least six, and the same covering, core and pair bound. Minimality puts a private axis of each witness outside the gain anchor. If each witness also has a private axis inside it, the crossing-pairs exclusion applies. Otherwise the proof uses the exchange with two outside private axes per witness, or the shared-core exchange when one witness has exactly one outside axis.")),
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
