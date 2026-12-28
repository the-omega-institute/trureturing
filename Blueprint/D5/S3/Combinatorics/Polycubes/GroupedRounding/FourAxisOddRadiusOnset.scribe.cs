using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes.GroupedRounding;

internal sealed class FourAxisOddRadiusOnsetDocument : IScribeDocumentDefinition
{
    private const string Polycubes = "D5/S3/Combinatorics/Polycubes/";
    private const string Grouped = Polycubes + "GroupedRounding/";
    private const string Module = Grouped + "FourAxisOddRadiusOnset";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every complete four-axis cover has zero grouped floor discrepancy.",
        H("Four axes have zero grouped floor discrepancy"),
        Blocks(
            Describe.Lean(DescribeId.Create("four-axis-grouped-floor-gap-zero"),
                DeclarationHandle.Create(Module + ".four_axis_floorGap_eq_zero"),
                H("Four-axis covers at every natural radius"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let the rows list all members of a finite cover on four axes. Repeated rows are allowed. At any natural radius the floor of half the difference between the real and parity-grid optimal scores is zero.")),
                    Paragraph(Text("Expand each real group label into equal axis labels. The axis labels lie between the radius parity and the radius. Conversely, summing parity-grid axis labels over their groups gives allowed grouped labels and preserves the signed row scores.")),
                    Paragraph(Text("Use the inclusion-minimal rows to construct a single grid witness. Every original row contains one of these rows and has at least its score because the axis labels are nonnegative. The four-axis antichains split into families of at most three rows, uniform-rank families, and two complementary mixed-rank stars. A family of at least four pairs contains a disjoint pair.")),
                    Paragraph(Text("The few-row rounding theorem handles up to three rows. Constant grid labels suffice in the uniform-rank cases and for the star with a singleton. In the complementary star, set the pivot label to the radius and round the common leaf label up from half the radius to the parity grid. The resulting score loses at most three halves. Grid feasibility in the real box bounds the difference from below by zero, so taking half and flooring gives zero."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("four-axis-physical-cutoff-zero"),
                DeclarationHandle.Create(Module + ".physical_cutoff_through_four_axes"),
                H("Least uniform cutoff through four bilateral axes"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Apply the finite cutoff criterion to the original reachable-rectangle model with its complete exact listing and one varying exceptional pattern. The four-axis floor gap is zero at both radii in every comparison. Together with the theorem through three axes, this yields zero as the least natural cutoff for at most four bilateral axes.")),
                    Paragraph(Text("The five-axis example has a positive grouped discrepancy at radius three. A positive discrepancy is compatible with a periodic discrepancy. The result leaves the least uniform cutoff in general dimension open."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "FiniteOddRadiusOnset")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "OddRadiusOneExceptionEventual")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "OddRadiusOneExceptionPeriod")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "SmallOddRadiusOnset")),
            DocumentEdge.Dependency.Create(GidRef.Create(Polycubes + "ParityScoreRounding"))
        ]));
}
