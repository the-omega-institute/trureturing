using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability.CategoricalScale;
internal sealed class CategoricalZeroCoordinateExtensionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CategoricalZeroCoordinateExtension", H("Identity-coordinate extension preserves exact full determinant maxima"), Blocks(
            Paragraph(Text("Appending one independently measured integer coordinate to a surjective integral matrix forces that coordinate to zero in the kernel. Its new full minors are controlled by elementary cofactor expansion in the independent row, and a previous minor is attained unchanged by selecting the new coordinate first. Iteration creates exactly one forced-zero virtual coordinate per actual bridge, allowing surjective signed-copy kernel transfer without changing the existing transfer theorem.")),
            Describe.Lean(DescribeId.Create("zero-extend-surjective"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalZeroCoordinateExtension.zero_extend_surjective"),
                H("Exact integral surjectivity after one extension"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Set the newly measured coordinate and solve the original signed integer system."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("zero-extend-kernel-iff"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalZeroCoordinateExtension.zero_extend_kernel_iff"),
                H("One added coordinate is forced to zero"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The independent first row and unchanged old rows characterize the full kernel."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("zero-extend-full-minor-cap"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalZeroCoordinateExtension.zero_extend_full_minor_cap"),
                H("Preserve the full determinant cap"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Repeated selections give zero; otherwise expand the determinant in the single independent row."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("zero-extend-full-minor-attainment"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalZeroCoordinateExtension.zero_extend_full_minor_attainment"),
                H("Preserve every original selected determinant"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Select the new independent column first and the original panel afterward."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("zero-pad-surjective"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalZeroCoordinateExtension.zero_pad_surjective"),
                H("Repeated extension remains surjective"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Induct by adjoining a measured independent coordinate."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("zero-pad-full-minor-cap"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalZeroCoordinateExtension.zero_pad_full_minor_cap"),
                H("All repeated-extension full minors bounded"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Apply the one-coordinate cofactor bound at every iteration."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("zero-pad-full-minor-attainment"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalZeroCoordinateExtension.zero_pad_full_minor_attainment"),
                H("The original full determinant maximum is still attained"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Extend an attaining panel by the new measured independent column at each step."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("zero-pad-kernel-iff"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalZeroCoordinateExtension.zero_pad_kernel_iff"),
                H("Exact original kernel and all virtual zeros"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The embedded original coordinates form precisely the original kernel, and all other entries vanish."))), DescribeRole.Theorem)
        )));
}
