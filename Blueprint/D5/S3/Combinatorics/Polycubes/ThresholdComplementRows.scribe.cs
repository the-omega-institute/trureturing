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
            Describe.Lean(DescribeId.Create("toward-complement"),
                DeclarationHandle.Create(Module + ".towardComplement"),
                H("Order rows by disagreement with an anchor"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Inside the anchor compare by reverse inclusion. Outside the anchor compare by inclusion. " +
                    "Together these compare the sets of axes on which the rows disagree with the anchor."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("covering-anchors-avoid-three-incomparable"),
                DeclarationHandle.Create(Module + ".covering_anchors_avoid_three_incomparable"),
                H("Covering anchors force a comparison"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let two distinct minimal winning rows cover all axes. In a complete two-change listing, " +
                    "three minimal winners all containing their common axes cannot be pairwise incomparable " +
                    "in the disagreement order. On common axes the anchors and all three other rows agree. " +
                    "On the remaining axes the anchors disagree, and the order of the five selected rows " +
                    "forces a directed comparison common to those axes."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("minimal-same-of-subset"),
                DeclarationHandle.Create(Module + ".minimal_same_of_subset"),
                H("Winning subset of a minimal winner"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every winning subset of a minimal winner is the entire row."))),
                DescribeRole.Theorem),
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
                        "For a pair of rows of sizes two and four, the two-axis minimal winner meets both " +
                        "anchors. Its oriented support is incomparable with that of every other distinct " +
                        "minimal winner except the two anchors. The weight comparison forces either a proper " +
                        "winning subset of the four-axis row or a third minimal winner whose oriented support " +
                        "is incomparable with those of both given rows. " +
                        "For two triples, any winning set of size at most two contains a minimal winner. " +
                        "Pair that subset with one of the given minimal triples. Their intersection has size " +
                        "at most one by minimality, so their cost is at most radius plus four, below the axis " +
                        "count. Thus every winning triple is minimal. A heaviest-axis exchange, a " +
                        "crossed trade, or replacement in a complementary row supplies a third incomparable " +
                        "winner. The cases correspond to the placement of the four private axes."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("triple-weight"),
                DeclarationHandle.Create(Module + ".triple_weight"),
                H("Weight of three distinct axes"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The weight of a row of three distinct axes is the sum of their weights."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("winner-of-triple-weight"),
                DeclarationHandle.Create(Module + ".winner_of_triple_weight"),
                H("Minimal winners of size three"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If all sets of size at most two lose, every winning row on three distinct axes is minimal."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("two-axis-row-pair-obstruction"),
                DeclarationHandle.Create(Module + ".two_axis_row_pair_obstruction"),
                H("A two-axis winner obstructs a larger companion"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A complete two-change listing cannot contain two complementary minimal winners and two further minimal winners that share one axis when one of the further winners has two axes and the other has more than two. Both further rows are distinct from the anchor containing the shared axis."))), DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdPairCarriers")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalThresholdObstruction")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalRowFiber"))
        ]));
}
