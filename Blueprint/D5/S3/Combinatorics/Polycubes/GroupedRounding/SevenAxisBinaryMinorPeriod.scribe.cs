using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes.GroupedRounding;

internal sealed class SevenAxisBinaryMinorPeriodDocument : IScribeDocumentDefinition
{
    private const string Grouped = "D5/S3/Combinatorics/Polycubes/GroupedRounding/";
    private const string Module = Grouped + "SevenAxisBinaryMinorPeriod";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A small-order binary determinant bound gives a shorter common radius step on seven axes.",
        H("A common radius step of 5040 on seven axes"),
        Blocks(
            Describe.Lean(DescribeId.Create("seven-axis-step-5040-at-explicit-onset"),
                DeclarationHandle.Create(Module + ".physical_step5040_at_explicit_onset"),
                H("Step 5040 at the uniform onset"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take a reachable wall-free rectangle with seven indexed bilateral "
                        + "axes, distance at least seven and a complete listing of an exact cover. "
                        + "Write the odd radius as r = 2n + 1. Take n at least the product of the "
                        + "existing half-period and small bounds for seven axes. When widths r + 1 "
                        + "and r + 5041 both have a least attainable tick, the corresponding "
                        + "errors at radii r and r + 5040 agree.")),
                    Paragraph(Text("Choose an optimal vertex of the unit-box score polytope with "
                        + "the score inside its auxiliary bounds. At least one label is at an "
                        + "endpoint, leaving at most six free labels. The tight score equations "
                        + "have right-hand sides of the same parity. Subtracting each tight row from "
                        + "the reference row and dividing by two leaves integral right-hand sides. Multiplying each "
                        + "column by the corresponding reference-row sign makes the matrix binary. "
                        + "Lean checks the upper bound of nine on their determinant magnitudes "
                        + "using sign-row normalization, the Fischer inequality and 64 consecutive "
                        + "block patterns. Thus the least common multiple 2520 clears the "
                        + "denominators of a direction suitable for both the real and odd-grid scores. "
                        + "Their floor gap eventually repeats by step 5040. The established uniform "
                        + "period transports the gap equality back to the existing onset.")),
                    Paragraph(Text("The binary determinant bound is classical. For the order-seven "
                        + "sign-matrix problem and its history, see "
                        + "https://arxiv.org/html/2104.06756v2#S6. The use of that bound here "
                        + "is the step from the determinant estimate to the score-gap period. "
                        + "The dimension-descent theorem requires a common radius step to be a "
                        + "multiple of 120. The least common step on seven axes is open."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "UniformOddRadiusPeriod")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "CommonPeriodAxisLift"))
        ]));
}
