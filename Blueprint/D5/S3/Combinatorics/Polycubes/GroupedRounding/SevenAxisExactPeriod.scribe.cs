using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes.GroupedRounding;

internal sealed class SevenAxisExactPeriodDocument : IScribeDocumentDefinition
{
    private const string Grouped = "D5/S3/Combinatorics/Polycubes/GroupedRounding/";
    private const string Module = Grouped + "SevenAxisExactPeriod";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The least positive common eventual radius step on seven bilateral axes is 5040.",
        H("The exact common seven-axis radius period"),
        Blocks(
            Describe.Lean(DescribeId.Create("seven-axis-common-period-iff-divisibility"),
                DeclarationHandle.Create(Module + ".physical_common_period_seven_iff"),
                H("Common half-steps are multiples of 2520"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("A natural half-step p admits one eventual onset that works "
                        + "for every reachable wall-free rectangle with seven indexed bilateral "
                        + "axes, distance at least seven and a complete listing of an exact cover "
                        + "if and only if 2520 divides p. For each such rectangle and cover, "
                        + "at every odd radius 2n + 1 at or beyond that onset, the errors are equal "
                        + "at the respective least attainable ticks for widths 2n + 2 and 2(n + p) + 2.")),
                    Paragraph(Text("Three threshold covers force half-step factors seven, eight and "
                        + "nine. At one radius residue in each cover, a weighted sum of row scores "
                        + "forces tight rows and hence an even coordinate at any grid score close "
                        + "enough to the real optimum. At another residue, odd grid labels attain "
                        + "a score within two of the real optimum. A common period must preserve "
                        + "these unequal floor gaps.")),
                    Paragraph(Text("The six-axis period theorem supplies the additional factor 60. "
                        + "The least common multiple of 60, 7, 8 and 9 is 2520. The established "
                        + "radius step 5040 preserves the gaps from the explicit onset. Iterating "
                        + "that equality supplies every multiple."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "CommonPeriodAxisLift")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "SevenAxisBinaryMinorPeriod")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "SevenAxisStep120")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "RealAxisScores"))
        ]));
}
