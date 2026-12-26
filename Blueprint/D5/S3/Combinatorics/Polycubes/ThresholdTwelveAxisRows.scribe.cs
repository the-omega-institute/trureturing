using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class ThresholdTwelveAxisRowsDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "ThresholdTwelveAxisRows";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Complementary anchors exclude the remaining two-axis gain at twelve axes.",
        H("The twelve-axis two-gain case"),
        Blocks(
            Describe.Lean(DescribeId.Create("complementary-twelve-excludes-two-gains"),
                DeclarationHandle.Create(Module + ".complementary_twelve_excludes_two_gains"),
                H("Two gains with complementary anchors at twelve axes"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use one complete nonempty listing of all minimal winners of a natural-weight threshold with at most two changes per axis. Take twelve axes and r=3. Let two complementary minimal winning anchors cover all axes. Two further minimal winners have sizes summing to eight, and the first anchor has row-size parity opposite to that of the first witness. If their intersection has exactly two distinct axes and every minimal-winner pair has cost at least twelve, those witnesses cannot occur. A size-three witness contradicts the pair-cost bound against the two disjoint anchors. Otherwise both witnesses have size four, and exchanges resolve the split and same-anchor placements."))), DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdCoveringExchanges")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdComplementRows")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdPairCarriers")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalRowFiber"))
        ]));
}
