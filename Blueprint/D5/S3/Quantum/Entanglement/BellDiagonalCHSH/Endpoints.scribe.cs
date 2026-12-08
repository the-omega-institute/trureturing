using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.BellDiagonalCHSH;

internal sealed class EndpointsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sharp endpoint limits of the violation fraction.",
        H("Sharp endpoint limits of the violation fraction"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("quartic-bounds"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Endpoints.violation_small_bounds"),
                H("Two explicit wedge bounds"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For positive concurrence at most one eighth, the violating wedge is squeezed between two straight wedges. Their areas are quadratic in their widths, which are both of order the square of concurrence."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("quartic-limit"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Endpoints.violation_quartic_limit"),
                H("Quartic onset"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Divide both wedge bounds by the fourth power of concurrence and take the right limit at zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("saturation-bounds"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Endpoints.saturation_area_bounds"),
                H("Cubic error in the centroid wedge"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Truncate the straight wedge by a width quadratic in the gap from the lower support endpoint. The truncated wedge fits inside the disk and the removed area is at most cubic in that gap."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("saturation-limit"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Endpoints.violation_saturation_limit"),
                H("Quadratic approach to saturation"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The gap from the lower support endpoint is linear in the concurrence deficit. Normalize the remaining area and divide by the squared deficit to obtain the left limit."))),
                DescribeRole.Theorem))));
}
