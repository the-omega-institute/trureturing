using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class ThirdTriangleDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ThirdTriangle.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Triangle forcing for exterior row classes.",
        H("The third factor"),
        Blocks(
            Describe.Lean(DescribeId.Create("third-triangle"),
                DeclarationHandle.Create(Prefix + "third_triangle"),
                H("Two triangular factors force a third"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In a decomposition of the complete graph on seven vertices into three degree-two factors, let red and green each contain a triangle. Their intersection has at most one vertex because they share no edge. Every edge between their exclusive vertices must be blue. Blue degree two forces one shared vertex and a blue four-cycle on the exclusive pairs. The remaining three vertices, including the shared vertex, form the blue triangle. The proof only needs degree two for blue and the specified triangle neighborhoods for red and green."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ExteriorIncidence"))]));
}
