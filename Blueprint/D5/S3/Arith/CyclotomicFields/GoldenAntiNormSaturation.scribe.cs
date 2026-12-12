using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;
internal sealed class GoldenAntiNormSaturationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Golden anti-unit norm saturation and marked capitulation",
        H("Golden anti-unit norm saturation and marked capitulation"), Blocks(
            Describe.Lean(DescribeId.Create("golden-anti-norm-saturation"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenAntiNormSaturation.saturation_persists"),
                H("An attained defect ceiling persists on higher layers"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The signed ambiguity budget and norm nesting force the same defect and zero minus part above the saturated level. The number-field supplier is written."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("golden-marked-extension-kernel"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenAntiNormSaturation.marked_extension_kernel"),
                H("The marked extension kernel has an exact divisibility criterion"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The extension multiplies the distinguished cyclic generator by a ramification power. The kernel is an exact divisibility identity, separate from arbitrary class capitulation."))), DescribeRole.Theorem))));
}
