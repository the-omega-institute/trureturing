using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class FixedTriangleDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FixedTriangle.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cross-orbit avoidance forces a triangle and a fourth edge on fixed points.",
        H("Fixed points in the shadow"),
        Blocks(
            Describe.Lean(DescribeId.Create("fixed-triangle-extra-edge"),
                DeclarationHandle.Create(Prefix + "fixed_triangle_extra_edge"),
                H("Avoiding one point in each orbit"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Each nine-set uses at most one moving orbit of size seven. Avoiding "
                    + "a point in each orbit leaves at most six moving points, so three fixed "
                    + "points form a triangle. A fourth active fixed point belongs to a member "
                    + "with at least two fixed points, giving another edge."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/Shadows"))]));
}
