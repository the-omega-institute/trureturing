using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.BellDiagonalCHSH;

internal sealed class DiskTriangleDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Area of a triangle clipped by a disk.",
        H("Area of a triangle clipped by a disk"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("volume-under-graph"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/DiskTriangle.volume_underGraph"),
                H("Area from interval sections"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Fubini integrates the Lebesgue length of each vertical interval. The height is continuous and nonnegative on the base interval."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("volume-triangle"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/DiskTriangle.volume_triangle"),
                H("Area of the triangle"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Integrating the linear height gives half the product of its base and its height."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("integral-arc"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/DiskTriangle.integral_arc"),
                H("The circular primitive"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Differentiate the square-root and arcsine terms inside the radius interval. Continuity at the endpoints permits the closed-interval integral."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("triangle-disk"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/DiskTriangle.volume_triangle_inter_disk"),
                H("Disk intersection area"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("When the radius lies between the two support endpoints, the section height follows the sloped side until the unique crossing and then follows the circular arc."))),
                DescribeRole.Theorem))));
}
