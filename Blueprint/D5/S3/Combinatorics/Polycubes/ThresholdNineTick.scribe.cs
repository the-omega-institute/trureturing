using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class ThresholdNineTickDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "ThresholdNineTick";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The grouped real score determines the exact odd-radius tick through nine extra axes.",
        H("Floored ticks through radius plus nine"),
        Blocks(
            Describe.Lean(DescribeId.Create("nine-axis-exclusion"),
                DeclarationHandle.Create(Module + ".nine_axis_exclusion"),
                H("No opposite-parity minimum-cost pairs through nine extra axes"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use a complete nonempty listing of minimal winners of a natural-weight threshold with at most two changes per axis. For odd r at least three and k≤r+9, there cannot be a global minimum pair of carrier cost in each row-size parity. This exclusion supplies the smaller-width cases of the ten-extra-axis argument."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("threshold-equal-floored-tick-through-nine"),
                DeclarationHandle.Create(Module + ".threshold_equal_floored_tick_through_nine"),
                H("Equal floored ticks through radius plus nine"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use one complete nonempty listing of all minimal winners of a natural-weight threshold with at most two changes per axis. If r is odd and at least three and k≤r+9, the real grouped score has an attained greatest value s. At natural distance D the grouped evaluator gives the natural conversion of the floor of (2(r+1)D−kr+s)/2. A loss of two requires opposite-parity global minima. A missing axis reduces the width. The covering case splits between one gain, two gains with singleton private parts, and the complementary twelve-axis case. In a wall-free rectangle with k bilateral axes, use absolute margin gaps as weights and the natural conversion of floor((2D − base capacity + total weight + 1)/2) as quota. The positive aligned sign selects the larger margin and selects the right margin at a tie. Require a nonempty feasible sign family, D at least k, a complete two-change order of the minimal positive sets and an attainable tick at width r+1. The rectangle identity then gives the least attainable tick. The remaining odd range for this proof is 3≤r≤k−10."))), DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdEightTick")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdCoveringOneGain")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdCoveringTwoGain")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdTwelveAxisRows")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdPairOptima")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdRelaxedTick")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "GroupedFillTick"))
        ]));
}
