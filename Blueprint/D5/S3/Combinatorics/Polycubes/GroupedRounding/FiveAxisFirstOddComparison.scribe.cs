using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes.GroupedRounding;

internal sealed class FiveAxisFirstOddComparisonDocument : IScribeDocumentDefinition
{
    private const string Polycubes = "D5/S3/Combinatorics/Polycubes/";
    private const string Grouped = Polycubes + "GroupedRounding/";
    private const string Module = Grouped + "FiveAxisFirstOddComparison";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The grouped floor gaps agree at radii one and five for five-axis natural-threshold covers with a single exceptional membership pattern.",
        H("The first odd-radius comparison on five axes"),
        Blocks(
            Describe.Lean(DescribeId.Create("five-axis-first-odd-comparison"),
                DeclarationHandle.Create(Module + ".refutes_first_odd_comparison_gap"),
                H("No discrepancy between radii one and five"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take a finite cover on five bilateral axes whose upward closure is given by natural weights and quota. List all rows of the cover, allowing repetitions. The designated occupied pattern differs from its initial value somewhere in the listing. Every other occupied pattern changes at most twice. There is no such cover and listing with unequal grouped floor gaps at radii one and five.")),
                    Paragraph(Text("At radius one the label box is a singleton, so the real and grid optima agree. At radius five sort the axes by descending weight. If a coalition wins, any coalition with at least as many members in each prefix also wins. This property places every sorted weighted family in the finite enumeration.")),
                    Paragraph(Text("For each certified family a parity-grid point supplies a lower bound. A nonnegative linear combination of the box and score inequalities cancels every axis label and bounds the real score strictly below that lower bound plus two. Nonnegative grid labels extend the lower bound from the inclusion-minimal rows to every row.")),
                    Paragraph(Text("The exceptional minimal family has masks 3, 13, 21, 25 and 30 with axis zero as the least significant bit. These five rows occur in every cover for that family. Their five membership columns are distinct. In every permutation of the five rows at least two columns change more than twice. Taking a subsequence can only decrease the change count, so extra or repeated rows cannot make the family eligible.")),
                    Paragraph(Text("Both floor gaps are therefore zero for this comparison. The later odd-radius comparisons and the least uniform cutoff in five dimensions require further results."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "FiniteOddRadiusOnset")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "FourAxisOddRadiusOnset")),
            DocumentEdge.Dependency.Create(GidRef.Create(Polycubes + "IntervalThresholdObstruction"))
        ]));
}
