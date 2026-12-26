using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class ThresholdCommonAxisRowsDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "ThresholdCommonAxisRows";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A single common anchor axis constrains small minimal winners.",
        H("Covering threshold anchors with one common axis"),
        Blocks(
            Describe.Lean(DescribeId.Create("common-axis-boundary-obstruction"),
                DeclarationHandle.Create(Module + ".common_axis_boundary_obstruction"),
                H("One shared anchor axis excludes the opposite parity"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Two minimal winning anchors cover the axes with exactly one common axis. The radius is at least three, " +
                        "the axis count is the radius plus six, and every minimal-winner pair has cost at least k + r. " +
                        "Two further minimal winners cannot both contain the anchor intersection, share exactly two axes, " +
                        "have four private axes in total, and have row-size parity opposite to both anchors. " +
                        "The same complete two-change listing is used for all of the rows.")),
                    Paragraph(Text(
                        "When the two further rows each have size four, a winning exchange of residual triples " +
                        "gives another minimal winner containing the common anchor axis. If a direct exchange loses, " +
                        "a replacement winner can be used. The minimum pair cost forces such a winner to retain " +
                        "the common axis when omitting it would leave at most one shared axis and a missing union axis. " +
                        "The three pairwise incomparable rows then contradict the covering anchor comparison.")),
                    Paragraph(Text(
                        "For sizes three and five, the smaller row contains the common anchor axis and one additional " +
                        "axis from each side. A comparison with a third winner would force its equality with the smaller " +
                        "row or with an anchor. A weight exchange therefore yields an incomparable third row or a proper " +
                        "winning subset of the larger row."))), DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdComplementRows")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdPairCarriers")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalRowFiber")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalThresholdObstruction"))
        ]));
}
