using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability.CategoricalScale;
internal sealed class CategoricalRawSignedCopyDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CategoricalRawSignedCopy", H("Exact intrinsic determinant transfer for arbitrary-rank signed kernel copies"), Blocks(
            Paragraph(Text("This module extracts the actual raw-image lattice factorization and determinant transfer to arbitrary rank, nullity and finite source and destination coordinates. It reuses the integral image factorization, exact signed kernel minor transfer and forced-zero extension theorems of the existing library.")),
            Describe.Lean(DescribeId.Create("raw-signed-copy-intrinsic"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRawSignedCopy.raw_signed_copy_intrinsic"),
                H("Arbitrary-rank exact raw image determinant cap and attainment"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A surjective integral source matrix with an attained positive maximal full-minor bound and an exact signed-copy raw kernel induces a genuine integral raw image lattice coordinate matrix of the same nullity. Its equality fibres are exactly those of the raw observation matrix, and the maximal full determinant bound is identical."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("signed-copy-zero-padded-raw-intrinsic"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRawSignedCopy.signed_copy_zero_padded_raw_intrinsic"),
                H("Exact determinant transfer with explicit forced-zero coordinates"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Adjoin an arbitrary finite set of forced-zero coordinates through the existing zero-column padding, transport the copy map to the padded coordinates and apply the generic raw signed-copy result. The exact determinant cap and attainment of the original source matrix are retained."))), DescribeRole.Theorem)
        )));
}
