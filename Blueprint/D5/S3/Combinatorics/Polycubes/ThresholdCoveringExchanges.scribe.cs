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
            Describe.Lean(DescribeId.Create("carriercost-of-sizes"),
                DeclarationHandle.Create(Module + ".carrierCost_of_sizes"),
                H("Carrier cost in terms of sizes and overlap"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At positive radius, carrier cost equals the two row sizes plus r−1 times the intersection size. This form compares the capacity of a replacement row with the pair-cost floor."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("crossing-pairs-excluded-on-shared-anchor"),
                DeclarationHandle.Create(Module + ".crossing_pairs_excluded_on_shared_anchor"),
                H("Crossing two rows sharing axes on one anchor"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use one complete nonempty listing of all minimal winners of a natural-weight threshold with at most two changes per axis. Let two distinct minimal winning anchors cover the axes. Two minimal winning witnesses contain both anchors’ common axes in their intersection. If their intersection lies in one anchor and each row has private axes on both sides of that anchor, their pair cannot attain the global minimum of the carrier cost for positive r. A winning exchange produces a third row, and minimality forces it to keep the axes needed for the order comparison."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("two-private-axes-on-same-side-excluded"),
                DeclarationHandle.Create(Module + ".two_private_axes_on_same_side_excluded"),
                H("Two replacement axes on one side"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use one complete nonempty listing of all minimal winners of a natural-weight threshold with at most two changes per axis. Let two distinct minimal winning anchors cover the axes, and two further minimal winners contain the common anchor axes. If each further row has two distinct private axes and all four lie on the same side of one anchor, their pair cannot attain the global carrier-cost minimum for positive r. Replace the lightest of these axes by either of the two private axes in the other row."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("single-outside-axis-exchange-with-shared-core-excluded"),
                DeclarationHandle.Create(Module + ".single_outside_axis_exchange_with_shared_core_excluded"),
                H("Exchange with a single outside axis and a shared core"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In a complete nonempty two-change order of natural threshold minimal winners, let covering anchors B and D share core K. The intersection L of witnesses A and C equals A intersected with B, contains K, and contains a selected axis outside K. If C has one axis outside B, D has an axis outside A and C, and for nonempty K the global pair-cost lower bound is k+r|K|, replacing the single outside axis or making a threshold trade forces three incomparable rows. In the direct replacement, compare the new row with D. Their union omits an axis and their intersection outside K contains at most the replacement axis. The cost bound forces the shared core to remain in the new row."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("single-outside-axis-exchange-excluded"),
                DeclarationHandle.Create(Module + ".single_outside_axis_exchange_excluded"),
                H("Exchange with a single outside axis"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In a complete nonempty two-change order of natural threshold minimal winners, let covering anchors B and D share core K. The intersection L of witnesses A and C equals A intersected with B, contains K, and contains a selected axis outside K. Require either empty K or L equal to K plus the selected axis. If C has one axis outside B, D has an axis outside A and C, and for nonempty K the global pair-cost lower bound is k+r|K|, replacing the single outside axis or making a threshold trade forces three incomparable rows and yields a contradiction."))), DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdComplementRows")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdPairCarriers")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalRowFiber")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalThresholdObstruction"))
        ]));
}
