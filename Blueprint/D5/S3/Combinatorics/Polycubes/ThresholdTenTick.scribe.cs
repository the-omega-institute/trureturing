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
            Paragraph(Text("The private radius_plus_ten_carrier_count counts nested carriers of equal cost at width k=r+10 for odd r≥3. Write I for the gain in the intersection of the distinct same-parity minimal winners A and C over the other pair B and D. Write P for the sum of the two private part sizes of A and C, and R for the common size of B and D plus the number of axes outside their union. Cost equality gives k=(r+1)I+P+R. Strict nesting gives I≥1, and minimality and parity give even P≥2. Either I=1, or I=2 with (r,P,R) equal to (3,2,3), (3,4,1), or (5,2,1).")),
            Paragraph(Text("The private nested_ten_excluded rules out a nested tie between opposite-parity global minima at width r+10 for distinct A and C. It uses the complete two-change order and the lower bound on every pair cost. If the larger union misses an axis, restriction gives the nine-extra-axis contradiction. If it covers all axes, R is the anchor intersection size. The one-gain exchange handles I=1. For I=2, P=2 gives one private axis per witness, and (r,P,R)=(3,4,1) gives the thirteen-axis exclusion.")),
            Paragraph(Text("The ten_axis_exclusion rules out a global minimum in each row-size parity class for the complete two-change order at odd r≥3 and k≤r+10. At k≤r+9 it applies the earlier exclusion. At k=r+10 it uses the general lower-bound theorem with nested_ten_excluded to force k≥r+11.")),
            Describe.Lean(DescribeId.Create("ten-axis-exclusion"),
                DeclarationHandle.Create(Module + ".ten_axis_exclusion"),
                H("Opposite parity minima are excluded through ten extra axes"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Under a complete nonempty two-change listing of all minimal natural threshold winners, odd r≥3 and k≤r+10 exclude a global carrier-cost minimum in each parity class. This supplies both the earlier-width case and the omitted-axis case of the eleven-extra-axis formula."))), DescribeRole.Theorem),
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
