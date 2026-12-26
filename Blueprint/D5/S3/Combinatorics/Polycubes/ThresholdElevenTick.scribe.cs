using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class ThresholdElevenTickDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "ThresholdElevenTick";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The grouped real score determines the exact odd-radius tick through eleven extra axes.",
        H("Floored ticks through radius plus eleven"),
        Blocks(
            Paragraph(Text("For nested carriers of the same cost, write I for the intersection gain, P for the total private-axis count of the smaller-union pair, and R for the size of the covering pair’s intersection plus the omitted-axis count. The relation k=(r+1)I+P+R leaves at most three gains. An omitted axis reduces to the ten-extra-axis theorem. In the covering cases, one gain uses the earlier exchange, two gains use the private-axis bounds, and three gains occur only at r=3 with one private axis per witness.")),
            Describe.Lean(DescribeId.Create("threshold-equal-floored-tick-through-eleven"),
                DeclarationHandle.Create(Module + ".threshold_equal_floored_tick_through_eleven"),
                H("Equal floored ticks through radius plus eleven"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Take natural weights and quota and a complete nonempty listing of all minimal winners with at most two changes per axis. If r is odd and at least three and k≤r+11, the real grouped score attains s and the grouped evaluator gives the natural conversion of the floor of (2(r+1)D−kr+s)/2 at natural distance D. For a wall-free rectangle, use absolute margin gaps and the threshold quota for feasible signs. Nonempty feasible signs, D≥k, a supplied complete two-change order and attainability at width r+1 identify this floor with the least attainable tick. The remaining odd range under this argument is 3≤r≤k−12."))), DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdTenTick")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdCoveringOneGain")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdCoveringTwoGain")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdTwoGainPrivateRows")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdOddSingletonGains")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdPairOptima")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdRelaxedTick")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "GroupedFillTick"))
        ]));
}
