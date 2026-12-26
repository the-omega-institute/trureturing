using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class ThresholdComplementRowsDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "ThresholdComplementRows";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A complementary pair obstructs a same-parity optimum formed by small intersecting rows.",
        H("Complementary anchors in a two-change threshold listing"),
        Blocks(
            Describe.Lean(DescribeId.Create("complementary-boundary-obstruction"),
                DeclarationHandle.Create(Module + ".complementary_boundary_obstruction"),
                H("No small optimal pair of the opposite parity"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Take a complete nonempty listing of the minimal winners of a natural-weight threshold. " +
                        "Each axis changes membership at most twice. At radius at least one and axis count at least " +
                        "radius plus five, suppose every minimal-winner pair costs at least the axis count. " +
                        "Two complementary minimal winners rule out two further minimal winners that each have " +
                        "at least two axes, share exactly one axis, have total size six, and have the same " +
                        "row-size parity opposite to the complementary winners.")),
                    Paragraph(Text(
                        "Orient each column by its disagreement with the first complementary row. Among any three " +
                        "further distinct rows, two of their oriented supports are comparable by inclusion. " +
                        "Indeed, restriction to the five positions preserves the change bound. For each of the " +
                        "finite orders of the five rows, the Boolean columns admitted by the bound with the two " +
                        "oriented anchor bits fixed force a common directed inclusion.")),
                    Paragraph(Text(
                        "For a pair of rows of sizes two and four, the two-axis winner is incomparable with " +
                        "every other non-anchor winner. A weight comparison using the four-axis row forces " +
                        "either a proper winning subset of that row or an additional incomparable winner. " +
                        "For two triples, a pair containing a winner of size at most two would cost less than " +
                        "the axis count. Thus any winning triple is minimal. A heaviest-axis exchange, a " +
                        "crossed trade, or replacement in a complementary row supplies a third incomparable " +
                        "winner. The cases correspond to the placement of the four private axes."))), DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdPairCarriers")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalThresholdObstruction")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalRowFiber"))
        ]));
}
