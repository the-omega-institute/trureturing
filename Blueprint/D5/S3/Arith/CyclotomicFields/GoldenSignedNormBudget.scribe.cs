using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;
internal sealed class GoldenSignedNormBudgetDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Mixed signed norm saturation and marked extension",
        H("Mixed signed norm saturation and marked extension"), Blocks(
            Describe.Lean(DescribeId.Create("golden-signed-first-norm-trichotomy"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenSignedNormBudget.signed_first_trichotomy"),
                H("The first signed budget has three exact alternatives"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The exact arithmetic implication uses the supplied reflection parity and unit quotient; the class-field proof is written."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("golden-mixed-signed-norm-saturation"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/GoldenSignedNormBudget.full_signed_saturation"),
                H("Mixed saturation fixes both signed obstructions on higher levels"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The genus and nesting inequalities force the full normalized budget. A separate lemma records the exact cyclic marked-minus kernel."))), DescribeRole.Theorem))));
}
