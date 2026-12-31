using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes.GroupedRounding;

internal sealed class CommonPeriodAxisLiftDocument : IScribeDocumentDefinition
{
    private const string Grouped = "D5/S3/Combinatorics/Polycubes/GroupedRounding/";
    private const string Module = Grouped + "CommonPeriodAxisLift";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Common eventual odd-radius steps descend to smaller axis counts.",
        H("Common periods under deletion of an axis"),
        Blocks(
            Describe.Lean(DescribeId.Create("common-period-descends-one-axis"),
                DeclarationHandle.Create(Module + ".physical_common_period_of_succ"),
                H("A common period descends one axis"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If a shift of 2p in the radius works from a common " +
                    "starting index for every reachable exact cover on k + 1 bilateral axes, " +
                    "it works for every such cover on k axes. Both statements compare the errors " +
                    "at the least attainable ticks and require the target distance to be at " +
                    "least the number of bilateral axes. Give the new axis zero threshold " +
                    "weight and omit it from all cover rows. At each odd radius the real and " +
                    "grid scores both decrease by one, so the floor gap is unchanged."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("common-step-above-six-divisible-by-120"),
                DeclarationHandle.Create(Module + ".every_common_period_above_six_dvd"),
                H("A necessary divisor in every dimension at least six"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For at least six bilateral axes, every common eventual " +
                    "radius shift 2p is divisible by 120. Descent to six axes gives the " +
                    "necessary factor using the exact six-axis classification."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "AxisCountCutoff")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "SixAxisExactPeriod"))
        ]));
}
