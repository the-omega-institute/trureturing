using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.RecordProfile;
internal sealed class PuncturedEvenBentRigidityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Dyadic divisibility of a punctured Walsh optimizer follows from Boolean degree and defect cost.", H("Dyadic divisibility from low Walsh defect"),
        Blocks(Describe.Lean(DescribeId.Create("walsh-dyadic-defect"),
            DeclarationHandle.Create("D5/S3/Quantum/Entanglement/StabilizerMultiEntropy/RecordProfile/PuncturedEvenBentRigidity.walsh_divisible_of_small_defect"),
            H("Dyadic divisibility from low Walsh defect"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("The first nonzero quotient bit has Boolean degree below its dyadic depth. Its support therefore consumes more squared defect than a competitive Walsh sign can afford."))),
            DescribeRole.Theorem))));
}
