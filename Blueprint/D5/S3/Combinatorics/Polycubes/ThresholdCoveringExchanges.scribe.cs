using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class ThresholdCoveringExchangesDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "ThresholdCoveringExchanges";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The global pair-cost minimum controls minimal winners inside crossed rows.",
        H("Crossed threshold rows"),
        Blocks(
            Describe.Lean(DescribeId.Create("crossing-pairs-excluded-on-shared-anchor"),
                DeclarationHandle.Create(Module + ".crossing_pairs_excluded_on_shared_anchor"),
                H("Crossing two rows sharing axes on one anchor"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use one complete nonempty listing of all minimal winners of a natural-weight threshold with at most two changes per axis. Let two distinct minimal winning anchors cover the axes. Two minimal winning witnesses contain both anchors’ common axes in their intersection. If their intersection lies in one anchor and each row has private axes on both sides of that anchor, their pair cannot attain the global minimum of the carrier cost for positive r. A winning exchange produces a third row, and minimality forces it to keep the axes needed for the order comparison."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("two-private-axes-on-same-side-excluded"),
                DeclarationHandle.Create(Module + ".two_private_axes_on_same_side_excluded"),
                H("Two replacement axes on one side"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use one complete nonempty listing of all minimal winners of a natural-weight threshold with at most two changes per axis. Let two distinct minimal winning anchors cover the axes, and two further minimal winners contain the common anchor axes. If each further row has two distinct private axes on the same side of one anchor, their pair cannot attain the global carrier-cost minimum for positive r. Replace the lightest of these axes by either of the two private axes in the other row."))), DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdComplementRows")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdPairCarriers")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalRowFiber")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalThresholdObstruction"))
        ]));
}
