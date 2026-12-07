using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.PhysicalCap;
internal sealed class CFMPPhysicalCornerDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "True face-row cosine and Gram criteria",
        H("True face-row cosine and Gram criteria"), Blocks(
            Describe.Lean(DescribeId.Create("physical-signed-box-corner"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalCorner.physical_corner_box_bound"),
                H("Propagate all sixteen signed face corners"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Separate concavity and the affine numerator sign give all four transverse role transfers. The maximum opposite-coordinate cosine occurs at raw length one, so the same certificate bounds the actual cosine across the full shared box."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("physical-gram-identity"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalCorner.cosine_gap_eq_scaled_gram"),
                H("Eliminate the square root for the ordinary-domain test"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In true face order the signed cosine square gap at one equals the negative Gram determinant times the positive target factor."))), DescribeRole.Theorem))));
}
