using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational;

internal sealed class SupportProjectionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The rational support projection",
        H("The rational support projection"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("tetrahedral-rational-support-projection"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralRational/SupportProjection.rational_support_projection"),
                H("The rational support projection"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every symmetric rational matrix has a symmetric idempotent rational projection with the same rank. The projection acts as the identity on the matrix by either left or right multiplication. Choose independent columns spanning the image, invert their Gram matrix over the rationals, and project along the perpendicular complement."))),
                DescribeRole.Theorem))));
}
