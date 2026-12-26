using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class ThresholdExtendedTickDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "ThresholdExtendedTick";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The real grouped score determines the exact tick through radius plus six axes.",
        H("Floored ticks through radius plus six"),
        Blocks(
            Describe.Lean(DescribeId.Create("extended-threshold-equal-floored-tick"),
                DeclarationHandle.Create(Module + ".extended_threshold_equal_floored_tick"),
                H("Equal floored ticks through radius plus six"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Give the axes natural weights and quota and list the minimal winners in one complete nonempty " +
                        "order with at most two membership changes per axis. Let r be odd and at least three, k be at most " +
                        "r + 6, and D be a natural distance. The real grouped score has a maximum s. The grouped tick " +
                        "is the floor of (2(r + 1)D − kr + s) / 2 converted by Int.toNat.")),
                    Paragraph(Text(
                        "A gap of two score units would force opposite parity optima with nested carriers. At k = r + 6 " +
                        "the private axes have total size two or four. Singleton private parts are already ruled out. " +
                        "With four, either the anchors leave one axis unused or their intersection consists of one axis. " +
                        "Deleting the unused axis preserves the selected winners, pair costs, row parities, and the " +
                        "two-change order. The resulting axis count is covered by the radius-plus-five theorem. " +
                        "With a common anchor axis the exchange obstruction excludes the remaining pairs.")),
                    Paragraph(Text(
                        "For the wall-free rectangular model, number the bilateral axes and use the absolute margin gaps " +
                        "as weights. The positive aligned sign selects the larger margin and selects the right margin " +
                        "at a tie. For h equal to twice D minus the base capacity, the natural quota is the Int.toNat " +
                        "conversion of floor((h + total weight + 1) / 2). The minimal winners give an inclusion cover " +
                        "for the aligned feasible positive sets. With nonempty feasible signs, D at least k and an " +
                        "attainable tick at width r + 1, the same formula gives the earliest such tick. " +
                        "The odd-radius range 3 ≤ r ≤ k − 7 remains open."))), DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdBoundaryTick")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdCommonAxisRows")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdPairOptima")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdRelaxedTick")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "GroupedFillTick"))
        ]));
}
