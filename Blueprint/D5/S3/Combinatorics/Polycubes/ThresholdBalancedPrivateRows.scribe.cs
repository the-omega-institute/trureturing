using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class ThresholdBalancedPrivateRowsDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "ThresholdBalancedPrivateRows";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A short witness forces an axis to remain in a winning anchor replacement.",
        H("The short-witness exchange for split gains"),
        Blocks(
            Describe.Lean(DescribeId.Create("split-gains-with-a-balanced-short-witness"),
                DeclarationHandle.Create(Module + ".split_gains_with_a_balanced_short_witness"),
                H("Split gains with a balanced short witness"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Take a complete nonempty list of minimal natural threshold winners with at most two membership changes per axis. Choose two covering winners with common axes K and two witness winners sharing K and two distinct gained axes, one on each anchor. The short witness meets each anchor in |K|+2 axes. Require positive radius and, for both anchors, their size plus the short witness size plus the radius to be at most k+|K|. Every pair of minimal winners, including repeats, has cost at least k+r|K|. The comparison of the two gain weights selects an anchor for a nondecreasing exchange. The pair-cost bound forces a minimal winner in the replacement to retain the short witness’s private axis on that anchor. Its incidences with the two witnesses contradict the order."))), DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdCoveringExchanges")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdComplementRows")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdPairCarriers")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalRowFiber"))
        ]));
}
