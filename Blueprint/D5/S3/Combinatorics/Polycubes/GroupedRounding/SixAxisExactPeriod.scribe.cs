using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes.GroupedRounding;

internal sealed class SixAxisExactPeriodDocument : IScribeDocumentDefinition
{
    private const string Polycubes = "D5/S3/Combinatorics/Polycubes/";
    private const string Grouped = Polycubes + "GroupedRounding/";
    private const string Module = Grouped + "SixAxisExactPeriod";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The positive common eventual odd-radius steps on six bilateral axes are exactly the multiples of 120.",
        H("The least common six-axis radius period"),
        Blocks(
            Describe.Lean(DescribeId.Create("six-axis-common-period-iff-divisibility"),
                DeclarationHandle.Create(Module + ".physicalCommonPeriod_six_iff_dvd"),
                H("Exact divisibility of common six-axis periods"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For every natural p, the physical errors at odd radii 2n + 1 "
                        + "and 2(n + p) + 1 agree from some common index onward exactly when 60 divides p. "
                        + "The family comprises reachable wall-free rectangles with six indexed bilateral "
                        + "axes, distance at least six and a surjective listing of an exact cover. At "
                        + "each width the error is the rounded-down relaxed time minus the least "
                        + "attainable tick.")),
                    Paragraph(Text("An optimal vertex of the homogeneous unit box has at least one label "
                        + "at an endpoint. Otherwise the vector of labels and the score would satisfy "
                        + "the homogeneous equations for the active rows and hence would vanish. "
                        + "The remaining at most five free labels give a denominator bound of six, "
                        + "so the least common multiple 60 produces an integral optimal direction. "
                        + "The floor of the real optimum and the grid optimum eventually share the "
                        + "increment from that direction. "
                        + "The converse uses three reachable threshold covers. Their errors require factors "
                        + "6, 8 and 10 in the radius shift. Together these factors require 120."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("six-axis-period-120-at-explicit-onset"),
                DeclarationHandle.Create(Module + ".six_axis_period_at_explicit_onset"),
                H("Step 120 from the explicit common starting index"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For a reachable wall-free rectangle with six indexed bilateral "
                        + "axes, distance at least six and a complete listing of an exact cover, "
                        + "take n at least QB with Q and B evaluated at six axes. The least ticks exist "
                        + "at widths 2n + 2 and 2(n + 60) + 2, and the corresponding physical errors agree.")),
                    Paragraph(Text("The common step 2Q allows both radii to advance together until "
                        + "the eventual equality for step 120 applies. Each advance preserves the "
                        + "error, so the equality holds at the original radii."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "UniformOddRadiusPeriod")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "ArbitraryCoverOddPeriod")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "OddRadiusTwoExceptionPeriod")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "FiniteOddRadiusOnset")),
            DocumentEdge.Dependency.Create(GidRef.Create(Polycubes + "ConvexFillRate"))
        ]));
}
