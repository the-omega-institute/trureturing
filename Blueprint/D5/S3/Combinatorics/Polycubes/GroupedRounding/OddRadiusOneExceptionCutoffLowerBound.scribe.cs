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
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "OddBlockThresholdModel")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalGroupedScore")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "OrderedFillProbe")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "GroupedFillTick"))
        ]));
}
