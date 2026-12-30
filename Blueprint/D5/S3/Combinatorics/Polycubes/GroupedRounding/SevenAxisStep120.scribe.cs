using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes.GroupedRounding;

internal sealed class SevenAxisStep120Document : IScribeDocumentDefinition
{
    private const string Grouped = "D5/S3/Combinatorics/Polycubes/GroupedRounding/";
    private const string Module = Grouped + "SevenAxisStep120";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A single threshold cover rules out 120 as a common eventual radius step on seven axes.",
        H("Step 120 fails on seven axes"),
        Blocks(
            Describe.Lean(DescribeId.Create("seven-axis-refutes-step-120"),
                DeclarationHandle.Create(Module + ".refutes_step120"),
                H("A persistent error difference at step 120"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Use the threshold cover with weights (7, 2, 2, 2, 2, 1, 1) and "
                        + "quota 9. For odd radius r at least seven, the real score optimum is r/7. "
                        + "At equality the heavy label is r, the four labels with weight two are "
                        + "2r/7, and the two labels with weight one are r/7.")),
                    Paragraph(Text("At r = 14h + 7, the four labels with weight two would have to "
                        + "be even to attain the real optimum. Every admissible grid label is odd "
                        + "and each row score is odd, so the grid optimum is at least two below "
                        + "the real optimum. At r = 14h + 1, with h positive, the grid attains "
                        + "2h − 1 and the floor gap is zero.")),
                    Paragraph(Text("Adding 120 to 14h + 7 gives 14(h + 9) + 1. This difference "
                        + "persists for arbitrarily large h. The sorted threshold window transfers "
                        + "the discrepancy to reachable wall-free rectangles with seven indexed "
                        + "bilateral axes, distance at least seven and complete listings of exact covers. "
                        + "The physical errors use the least attainable ticks at widths r + 1 and r + 121."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "UniformOddRadiusPeriod")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "RealAxisScores"))
        ]));
}
