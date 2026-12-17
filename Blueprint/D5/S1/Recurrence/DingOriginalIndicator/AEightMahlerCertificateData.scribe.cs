using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.DingOriginalIndicator;

internal sealed class DingAEightMahlerCertificateDataDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S1/Recurrence/DingOriginalIndicator/AEightMahlerCertificateData.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sparse arithmetic certificate data for the modulus-eight Mahler order proof.",
        H("Modulus-eight Mahler order certificate data"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("coefficient-samples"),
                DeclarationHandle.Create(Prefix + "sampleRows"),
                H("Digit-vector samples"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The 101 rows store the 21 retained digit coordinates "
                    + "at indices 0 through 100. The order proof recomputes the rows from "
                    + "the digit recurrence and uses testIndex to select 84 rows in pivot order."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("coefficient-factors"),
                DeclarationHandle.Create(Prefix + "coefficientLower"),
                H("Coefficient test factors"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The lower and upper factors of the degree-three coefficient "
                    + "test are stored as sparse lower rows and diagonal-starting upper rows. "
                    + "The order proof checks the factorization over the field of 101 elements."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("transition-permutations"),
                DeclarationHandle.Create(Prefix + "constantPerm"),
                H("Transition permutations and factors"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The constant and final transition matrices are evaluated "
                    + "at zero and 81 in the field of 101 elements. The order proof applies "
                    + "the stored row permutations and checks the corresponding triangular factors."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("observation-samples"),
                DeclarationHandle.Create(Prefix + "observationSamples"),
                H("Observation rows and factors"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The rows at common dilation levels zero through twenty "
                    + "are evaluated at two in the field of 101 elements. The order proof checks "
                    + "these rows against its observation recurrence and verifies the stored "
                    + "triangular factors at level twenty."))),
                DescribeRole.Definition))));
}
