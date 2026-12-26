using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class ThresholdSevenCommonAxesDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "ThresholdSevenCommonAxes";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Threshold exchanges constrain ties when the covering anchors share two axes.",
        H("Covering threshold anchors with two common axes"),
        Blocks(
            Describe.Lean(DescribeId.Create("two-common-axes-obstruction"),
                DeclarationHandle.Create(Module + ".two_common_axes_obstruction"),
                H("Two shared anchor axes exclude opposite-parity minimizing pairs"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "List all minimal winners of a natural-weight threshold in one complete nonempty order " +
                        "with at most two membership changes per axis. The radius r is positive and k equals r + 7. " +
                        "Two minimal winning anchors cover all k axes and share exactly two. Every pair of minimal " +
                        "winners has cost at least k + 2r. Two further minimal winners whose intersection is the " +
                        "common anchor axes plus one new axis cannot have sizes summing to ten and share a " +
                        "row-size parity opposite to both anchors.")),
                    Paragraph(Text(
                        "The smaller-union rows must have sizes four and six, six and four, or five and five. " +
                        "Exchanges either produce a smaller winner than the assumed global minimum permits or " +
                        "supply a third minimal winner. The replacement argument keeps the shared anchor axes " +
                        "by the same cost bound. The three disagreement sets are pairwise incomparable, " +
                        "contradicting the five-row comparison."))), DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdComplementRows")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdPairCarriers")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalRowFiber")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalThresholdObstruction"))
        ]));
}
