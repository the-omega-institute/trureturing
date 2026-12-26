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
                        "For a wall-free rectangle, number the k bilateral axes by a bijection from Fin k. " +
                        "Use absolute margin gaps as weights. The positive aligned sign selects the larger margin " +
                        "and selects the right margin at a tie. For h equal to twice D minus the base capacity, " +
                        "the natural quota is the Int.toNat conversion of floor((h + total weight + 1) / 2). " +
                        "The minimal winners are feasible positive sets and cover all feasible positive sets by inclusion. " +
                        "Use one complete nonempty listing of these winners with at most two adjacent changes per " +
                        "occupied membership column for the real grouped score and the grid evaluator. " +
                        "Suppose the feasible sign family is nonempty, D is at least k, r is odd and at least three, " +
                        "and k is at most r + 6. If some tick is attainable at width r + 1 and distance D, let n be " +
                        "the least such tick. GroupedFillTick.rectangle_tick_eq identifies the grid evaluator with some n, " +
                        "so n is the real-score floor above for k at most r + 6."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("missing-axis-restriction"),
                DeclarationHandle.Create(Module + ".no_opposite_optima_with_missing_axis"),
                H("Restrict a tie away from an unused axis"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If the four witnesses omit an axis, retain the rows omitting that axis in their original order and drop the column. The restricted problem inherits the complete two-change order and the same tied minimum. An exclusion through the smaller dimension therefore rules out the original tie."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("next-width-nested-obstruction"),
                DeclarationHandle.Create(Module + ".next_width_nested_obstruction"),
                H("The nested case at radius plus six"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("List all minimal winners of a natural-weight threshold in one complete nonempty order with at most two membership changes per axis. At odd radius at least three and exactly radius plus six axes, two row pairs attaining the same global minimum cost and drawn from opposite row-size parity classes cannot have the following arrangement. The first pair consists of distinct rows, its union is contained in the second pair's union, and its intersection strictly contains the second pair's intersection."))), DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdBoundaryTick")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdCommonAxisRows")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdPairOptima")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdRelaxedTick")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "GroupedFillTick"))
        ]));
}
