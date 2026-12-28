using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes.GroupedRounding;

internal sealed class OddRadiusOneExceptionPeriodDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "GroupedRounding/OddRadiusOneExceptionPeriod";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "One exceptional membership pattern suffices for a one-tick floor discrepancy at odd radius. For odd radii at least three, a fixed five-axis rectangle has this discrepancy exactly at radii congruent to three modulo four.",
        H("The odd-radius floor discrepancy with one exceptional pattern"),
        Blocks(
            Describe.Lean(DescribeId.Create("odd-radius-one-exception-period"),
                DeclarationHandle.Create(Module + ".actual_period"),
                H("The exact discrepancy for the five-axis rectangle"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take all five left margins equal to one, right margins (3, 4, 4, 6, 2), and coarse distance thirteen. The natural threshold has weights (2, 3, 3, 5, 1) and quota eight. In the complete minimal winning order 012, 13, 23 and 034, the digits denote axes numbered from zero. The five columns change (2, 1, 3, 1, 1) times.")),
                    Paragraph(Text("Write the radius as 2h+1 for an integer h at least one. The real optimum is h. The grid optimum is h minus one for even h and h minus two for odd h. At width 2h+2, the floor of the real-score tick formula is the actual least attainable tick plus the remainder of h on division by two.")),
                    Paragraph(Text("The four row scores sum to twice the fourth label minus twice the fifth. On the box from one to 2h+1, their average cannot exceed h. The labels (h, h+1, h+1, 2h+1, 1) attain that score. Equality forces all four rows to be tight and fixes these labels. Every grid score is odd. When h is odd, the second label at equality would be even, so the grid score is at most h minus two. The grid witnesses are (h-1, h+1, h+1, 2h+1, 1) for even h and (h, h, h, 2h+1, 1) for odd h. The exact grid timing inequality transfers both parity cases to the least tick."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("odd-radius-one-exception-floor-refutation"),
                DeclarationHandle.Create(Module + ".refutes_one_exception_odd_floor"),
                H("A single exceptional pattern can invalidate the odd-radius floor formula"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The proposed equality assumes an odd radius, distance at least the number of bilateral axes, and a complete nonempty order of minimal natural-threshold winners. The threshold winners are the feasible positive sets of the rectangle. Every occupied pattern except the designated one changes at most twice. The claim substitutes the real grouped optimum into the floor formula for the least attainable tick.")),
                    Paragraph(Text("At radius three in the five-axis rectangle, only axis two changes more than twice. The grid and real optima are minus one and one, respectively. The least attainable tick is forty-four and the floor of the real-score formula is forty-five."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdOddRadiusTick")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalThresholdObstruction")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "GroupedFillTick")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "FillTimePeriodicity")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ConvexFillRate"))
        ]));
}
