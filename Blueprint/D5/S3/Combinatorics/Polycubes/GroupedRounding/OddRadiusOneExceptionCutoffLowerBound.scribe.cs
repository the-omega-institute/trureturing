using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes.GroupedRounding;

internal sealed class OddRadiusOneExceptionCutoffLowerBoundDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Grouped = Directory + "GroupedRounding/";
    private const string Module = Grouped + "OddRadiusOneExceptionCutoffLowerBound";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Weighted rectangles in every dimension at least eight force a linear lower bound on the uniform odd-radius onset.",
        H("A lower bound for the odd-radius period cutoff"),
        Blocks(
            Describe.Lean(DescribeId.Create("one-exception-rectangle-cutoff-lower-bound"),
                DeclarationHandle.Create(Module + ".physical_lower_bound"),
                H("A reachable witness in every dimension at least eight"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For every k at least eight, there is a wall-free rectangle with k bilateral axes. Its left margins are one, its right margins are one plus the natural weights, and its distance is k plus the quota. The five cover rows generate the winning sets. One occupied membership pattern changes three times and every other pattern changes at most twice.")),
                    Paragraph(Text("The timing error is the integer floor of the real-score time minus the least attainable tick. The smallest natural number r0 for which the error at r+4 equals the error at r for every odd r at least r0 is 2 times floor(k/2) minus six. The equality fails at the preceding odd radius.")),
                    Paragraph(Text("The odd-block cover gives even dimensions. For an odd dimension, add an axis of weight 43 times the odd block size plus one and increase the quota by that weight. The extra axis belongs to every row and increases each optimal score by the radius. The exact grid tick and the floored real formula then change by the same amount. The least uniform cutoff for covers with one varying exceptional pattern remains open."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("natural-threshold-reachable-cover"),
                DeclarationHandle.Create(Module + ".natural_threshold_iff_reachable_cover"),
                H("Natural thresholds and reachable covers"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("A nonempty cover on k axes generates an upward family of sets. That family is exactly the feasible positive-set family of some reachable rectangle with k bilateral axes and distance at least k if and only if it consists of the winning sets for natural weights and a natural quota.")),
                    Paragraph(Text("The forward direction uses the same rectangle as the lower-bound witness. Its left margins are one, its right margins are one plus the corresponding weights, and its distance is k plus the quota. The full set reaches the quota because the cover is nonempty. Taking the larger margin on every axis then gives reachability.")),
                    Paragraph(Text("In the reverse direction, take the absolute bilateral margin differences as weights. The signed threshold plus the total weight, halved and rounded up, gives the quota after truncation at zero. This equivalence concerns cover realizability."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "OddBlockThresholdModel")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalGroupedScore")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "OrderedFillProbe")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "GroupedFillTick")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalThresholdObstruction")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ThresholdCoverSearch"))
        ]));
}
