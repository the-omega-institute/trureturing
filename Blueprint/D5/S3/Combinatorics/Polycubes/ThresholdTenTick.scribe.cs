using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class ThresholdTenTickDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "ThresholdTenTick";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The grouped real score determines the exact odd-radius tick through ten extra axes.",
        H("Floored ticks through radius plus ten"),
        Blocks(
            Describe.Lean(DescribeId.Create("threshold-equal-floored-tick-through-ten"),
                DeclarationHandle.Create(Module + ".threshold_equal_floored_tick_through_ten"),
                H("Equal floored ticks through radius plus ten"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use one complete nonempty listing of all minimal winners of a natural-weight threshold with at most two changes per axis. If r is odd and at least three and k≤r+10, the real grouped score has an attained greatest value s. At natural distance D the grouped evaluator gives the natural conversion of the floor of (2(r+1)D−kr+s)/2. A loss of two requires opposite-parity global minima. A missing axis reduces the width. The covering case splits between one gain, two gains with singleton private parts, and the thirteen-axis case with one common axis and four private axes in total. In a wall-free rectangle with k bilateral axes, use absolute margin gaps as weights and the natural conversion of floor((2D − base capacity + total weight + 1)/2) as quota. The positive aligned sign selects the larger margin and selects the right margin at a tie. Require a nonempty feasible sign family, D at least k, a complete two-change order of the minimal positive sets and an attainable tick at width r+1. The rectangle identity then gives the least attainable tick. The remaining odd range for this proof is 3≤r≤k−11."))), DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdNineTick")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdCoveringOneGain")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdCoveringTwoGain")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdThirteenAxisRows")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdPairOptima")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdRelaxedTick")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "GroupedFillTick"))
        ]));
}
