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
                        "Two minimal winning anchors cover the axes with exactly one common axis. The radius is positive, " +
                        "the axis count is the radius plus six, and every minimal-winner pair has cost at least k + r. " +
                        "Two further minimal winners cannot both contain the anchor intersection, share exactly two axes, " +
                        "have four private axes in total, and have row-size parity opposite to both anchors. " +
                        "The same complete two-change listing is used for all of the rows.")),
                    Paragraph(Text(
                        "When both further rows have size four, remove the common anchor axis to get two triples. " +
                        "If the private axes of the triples have the same distribution across the two anchor sides, " +
                        "one of two crossed triples wins at the reduced quota. It lifts to a third minimal winner. " +
                        "If the distributions differ, a winning direct exchange also lifts. If that exchange loses, " +
                        "a larger anchor replacement wins. The pair-cost minimum forces a minimal winner inside " +
                        "the replacement to retain the common axis, since omitting it leaves at most one shared " +
                        "axis with a given row and leaves an axis outside their union. In each case three pairwise " +
                        "incomparable rows contradict the covering-anchor comparison.")),
                    Paragraph(Text(
                        "For sizes three and five, the smaller row contains the common anchor axis and one private " +
                        "axis from each side. A comparison with another minimal winner containing the common axis " +
                        "forces equality with the smaller row or an anchor. The weight exchange gives either a proper " +
                        "winning subset of the larger row or a third minimal winner that retains the common axis by " +
                        "the pair-cost minimum and is incomparable with both given rows."))), DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdCoveringExchanges")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdComplementRows")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdPairCarriers")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalRowFiber")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalThresholdObstruction"))
        ]));
}
