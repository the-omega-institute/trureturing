using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.BellDiagonalCHSH;

internal sealed class CornerTransportDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Area transport between Bell corners.",
        H("Area transport between Bell corners"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("signed-slice"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/CornerTransport.signed_slice_iff"),
                H("The positive concurrence planes"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The paired sign changes permute the Bell weights and carry the same unsigned triangle onto each signed corner."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("intrinsic-distance"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/CornerTransport.intrinsic_distance_sq"),
                H("Orthonormal coordinates"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The squared distance in these coordinates equals the squared Euclidean distance along the signed concurrence plane."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("gram-area"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/CornerTransport.volume_intrinsic"),
                H("The constant area factor"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two orthonormal plane coordinates have Jacobian of absolute value square root of three relative to the first two unsigned correlations."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("signed-sublevel"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/CornerTransport.signed_sublevel_area"),
                H("Area preservation under paired sign changes"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Changing the signs preserves both the squared score and the chart area."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("intrinsic-cdf"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/CornerTransport.cdf_eq_intrinsic"),
                H("The Euclidean area ratio"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The constant Gram factor cancels in the normalized sublevel probability."))),
                DescribeRole.Theorem))));
}
