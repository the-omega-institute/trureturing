using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;
internal sealed class ReflectionUnitSupplierDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Golden-unit norm supplier from reflection units",
        H("Golden-unit norm supplier from reflection units"), Blocks(
            Describe.Lean(DescribeId.Create("golden-reflection-unit-supplier"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/ReflectionUnitSupplier.norm_iff_reflection_power"),
                H("Norm exponent one is equivalent to a reflection-fixed divisibility witness"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Averaging an anti-invariant unit over the reflection supplies the fixed witness. The exact number-field application and root-test algorithm are written separately; no WSS prime is produced or ruled out."))), DescribeRole.Theorem))));
}
