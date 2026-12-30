using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes.GroupedRounding;

internal sealed class PreviousDimensionPeriodDocument : IScribeDocumentDefinition
{
    private const string Grouped = "D5/S3/Combinatorics/Polycubes/GroupedRounding/";
    private const string Module = Grouped + "PreviousDimensionPeriod";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The common radius step uses one fewer free coordinate.",
        H("A common radius step from the preceding dimension"),
        Blocks(
            Describe.Lean(DescribeId.Create("previous-dimension-period-at-explicit-onset"),
                DeclarationHandle.Create(Module + ".physical_period_at_explicit_onset"),
                H("The preceding dimension bound at the explicit onset"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let k be a positive number of bilateral axes. For a " +
                        "reachable wall-free rectangle at distance at least k, take a complete " +
                        "listing of an exact cover. At odd radius 2n + 1, compare the least-tick " +
                        "errors at that radius and after the radius step twice the half-period " +
                        "bound for k minus one axes. If n is at least the existing product of " +
                        "the half-period and small bounds for k axes, the two errors agree.")),
                    Paragraph(Text("An endpoint label in the unit-box optimum leaves at most " +
                        "k minus one free labels. The resulting integral direction gives both " +
                        "optimal scores the same eventual increment after taking the real floor. " +
                        "Advance both radii by the established common period until that equality " +
                        "applies, then use the established period to transport it back."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "SixAxisExactPeriod")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "UniformOddRadiusPeriod"))
        ]));
}
