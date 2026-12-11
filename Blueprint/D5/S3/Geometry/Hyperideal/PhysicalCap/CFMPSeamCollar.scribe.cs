using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.PhysicalCap;

internal sealed class CFMPSeamCollarDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact hyperideal seam collars from a common face Gram",
        H("Exact hyperideal seam collars from a common face Gram"), Blocks(
            Describe.Lean(DescribeId.Create("cfmp-seam-open-radial-metric"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPSeamCollar.open_metric_collar"),
                H("A strict face point has an open two-sided metric collar"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The shared face block supplies the common tangential projection. The two strictly negative full Gram determinants make the two remaining normal squares positive. A negative square-root ratio reverses the omitted coordinate, fixes every point of the shared face, and defines mutually inverse extensions. On an open neighborhood of the strict face point, the target half is precisely the opposite signed half; the normalized radial metric agrees across the extension."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-seam-actual-center"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPSeamCollar.actual_hyperideal_face_center_collar"),
                H("The barycentric center supplies the strict point in a hyperideal face"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For the literal three-by-three face block with its three length coshes greater than one, the face determinant is negative and the common barycentric center obeys every strict nonincident truncation condition. No independent center witness is needed."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-seam-physical-determinant"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPSeamCollar.fullGram_eq_physicalCorner"),
                H("The split full Gram determinant is the physical corner polynomial"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The labels group the four cross entries by the two physical faces incident to the chosen edge, not by its endpoints. This identifies the scalar of the existing capped determinant certificate. Edge and vertex neighborhoods and a global metric quotient are separate from this face result."))), DescribeRole.Theorem))));
}
