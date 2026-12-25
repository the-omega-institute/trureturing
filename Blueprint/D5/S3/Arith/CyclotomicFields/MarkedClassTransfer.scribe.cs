using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;
internal sealed class MarkedClassTransferDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Mixed norm and extension maps in the cyclic class model",
        H("Mixed norm and extension maps in the cyclic class model"), Blocks(
            Describe.Lean(DescribeId.Create("marked-transfer-mixed-image-card"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/MarkedClassTransfer.mixed_image_card"),
                H("Equal image orders across the cyclic class model"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Construct additive homomorphisms modeling norm and ideal extension on cyclic class coordinates by quotient lifting, and compute both image subgroup cardinalities from the additive order of their generators. The attachment of these coordinates to the number-field ideal class groups is a written proof."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marked-transfer-mixed-kernel-card"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/MarkedClassTransfer.mixed_kernel_card"),
                H("Exact kernel cardinalities of both cyclic model maps"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The finite-group cardinal identity applied to the cyclic model homomorphisms yields both exact kernel orders, including the saturated trivial-image cases. The number-field norm and ideal extension attachment remains written."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marked-transfer-mixed-composition"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/MarkedClassTransfer.mixed_composition"),
                H("Both cyclic model transfer compositions are degree multiplication"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two homomorphisms on cyclic class coordinates compose in both orders to the stated relative-degree multiplication. Their identification with actual norm and ideal extension in the conditional number-field triangle is a written proof."))), DescribeRole.Theorem))));
}
