using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class ThresholdCoveringTwoGainDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "ThresholdCoveringTwoGain";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Covering anchors exclude a two-axis gain when each witness has a single private axis.",
        H("Two gains with singleton private parts"),
        Blocks(
            Describe.Lean(DescribeId.Create("winning-replacement"),
                DeclarationHandle.Create(Module + ".winning_replacement"),
                H("Replacing an axis by one of greater or equal weight"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In a winning row, replace an axis by an absent axis whose weight is at least as large. The sum of weights still meets the threshold."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("covering-two-gains-with-singleton-private-parts"),
                DeclarationHandle.Create(Module + ".covering_two_gains_with_singleton_private_parts"),
                H("Two gains with a single private axis per row"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use one complete nonempty listing of all minimal winners of a natural-weight threshold with at most two changes per axis. Let r be odd with r at least three. Two minimal winning anchors cover k axes with common core K, where k=|K|+2r+4. Two minimal winners of size |K|+3 intersect in K and two distinct additional axes. If the first anchor size has the opposite parity and every pair costs at least (r+1)|K|+2r+4, the witnesses cannot occur. The global bound forces sufficiently large anchors. Crossed replacements deal with the split placement of the two gains; a weight trade covers the same-anchor placement."))), DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdComplementRows")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdPairCarriers")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalRowFiber")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalThresholdObstruction"))
        ]));
}
