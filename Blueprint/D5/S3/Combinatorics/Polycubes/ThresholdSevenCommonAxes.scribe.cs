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
            Describe.Lean(DescribeId.Create("smaller-witness-at-a-common-core"),
                DeclarationHandle.Create(Module + ".smaller_witness_at_a_common_core"),
                H("A singleton private part at a shared core"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use one complete nonempty listing of all minimal winners of a natural-weight threshold with at most two changes per axis. Let two minimal winning anchors cover k axes and share K. A minimal winner of size |K|+2 and a larger minimal winner of the same row-size parity intersect in K and one additional axis. If both anchors have the opposite parity and all minimal-winner pairs cost at least k+r|K|, the witnesses cannot occur."))), DescribeRole.Theorem),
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
                        "contradicting the five-row comparison."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("four-private-axes-with-common-core-obstruction"),
                DeclarationHandle.Create(Module + ".four_private_axes_with_common_core_obstruction"),
                H("The covering-anchor exchange with a shared core"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Use a complete nonempty two-change listing of all minimal winners of a natural-weight threshold. " +
                    "Two minimal winners cover the k axes and have common core K. The positive radius r satisfies " +
                    "k = r + |K| + 5, and each minimal-winner pair costs at least k + r|K|. Suppose two other " +
                    "minimal winners intersect in K and one additional axis outside K. If their row sizes sum to " +
                    "2|K| + 6, they cannot share a parity opposite to both anchors. The same inequalities govern " +
                    "the exchange because the global pair bound preserves each common axis in the required replacement."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("three-seven-single-core-exclusion"),
                DeclarationHandle.Create(Module + ".three_seven_single_core_exclusion"),
                H("A small row and a larger companion with the same core"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "In the same complete two-change order, suppose two minimal winning anchors cover the axes with " +
                    "common core K and every minimal-winner pair costs at least k + r|K|. Two further minimal " +
                    "winners intersect in K plus one axis outside K, and their sizes are |K| + 2 and |K| + 6. " +
                    "Their common row-size parity cannot be opposite to the parities of both anchors."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdCoveringExchanges")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdComplementRows")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdPairCarriers")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalRowFiber")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalThresholdObstruction"))
        ]));
}
