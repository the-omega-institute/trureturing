using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes.GroupedRounding;

internal sealed class ArbitraryCoverOddPeriodDocument : IScribeDocumentDefinition
{
    private const string Polycubes = "D5/S3/Combinatorics/Polycubes/";
    private const string Grouped = Polycubes + "GroupedRounding/";
    private const string Module = Grouped + "ArbitraryCoverOddPeriod";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every fixed cover has an eventual period for its odd-radius floor discrepancy.",
        H("Eventual odd-radius periodicity for a fixed cover"),
        Blocks(
            Describe.Lean(DescribeId.Create("fixed-cover-odd-floor-period"),
                DeclarationHandle.Create(Module + ".floor_gap_eventual_odd_period"),
                H("The grouped floor discrepancy eventually repeats"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fix a finite family of rows on k axes and a complete listing of that family. "
                        + "There are natural numbers q greater than zero and K such that the grouped floor discrepancy "
                        + "at radius 2(n + q) + 1 equals the discrepancy at radius 2n + 1 for all n at least K.")),
                    Paragraph(Text("A rational maximizer of the homogeneous score problem on the nonnegative unit box gives "
                        + "an integral direction after clearing denominators. Doubling the direction preserves parity and raises "
                        + "both the rounded real optimum and the grid optimum by at least the same integer amount. The homogeneous "
                        + "problem bounds both scores from above. In each residue class, the nonnegative integer residual can "
                        + "only decrease, so both score increments are eventually exact. Their common increment cancels in the gap."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("fixed-cover-odd-tick-period"),
                DeclarationHandle.Create(Module + ".physical_gap_eventual_odd_period"),
                H("The physical least-tick discrepancy has the same period"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For a reachable wall-free rectangle at distance at least the number of bilateral axes, "
                        + "take a complete listing of an exact cover. At odd radii 2n + 1 and 2(n + q) + 1, compare the "
                        + "floored relaxed timing estimate with the least attainable tick at the corresponding width, when "
                        + "both ticks exist. The exact-cover readout identifies these errors with the grouped discrepancies.")),
                    Paragraph(Text("The period and starting radius may depend on the cover. This result places no limit on "
                        + "the number of varying membership patterns. The least period and a numerical starting radius remain "
                        + "separate questions."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Polycubes + "FillTimePeriodicity")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "FiniteOddRadiusOnset")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "RealAxisScores"))
        ]));
}
