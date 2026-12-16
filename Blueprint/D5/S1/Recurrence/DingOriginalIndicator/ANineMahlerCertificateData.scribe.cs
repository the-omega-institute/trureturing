using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.DingOriginalIndicator;

internal sealed class DingANineMahlerCertificateDataDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S1/Recurrence/DingOriginalIndicator/ANineMahlerCertificateData.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sparse arithmetic certificate data for the modulus-nine Mahler order proof.",
        H("Modulus-nine Mahler order certificate data"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("coefficient-samples"),
                DeclarationHandle.Create(Prefix + "sampleRows"),
                H("Digit-vector samples"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The 93 rows store the 22 retained digit coordinates "
                    + "at indices 0 through 92. The order proof recomputes the rows from "
                    + "the digit recurrence and uses testIndex to select 46 rows."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("coefficient-factors"),
                DeclarationHandle.Create(Prefix + "coefficientLower"),
                H("Coefficient test factors"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The lower and upper factors of the coefficient "
                    + "minor use a pivot row permutation, sparse lower rows and "
                    + "diagonal-starting upper rows. "
                    + "The product certificate gives determinant 62 modulo 101."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("transition-permutations"),
                DeclarationHandle.Create(Prefix + "constantPerm"),
                H("Transition permutations and factors"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The constant and final transition matrices are evaluated "
                    + "at zero and 97 in the field of 101 elements. The order proof applies "
                    + "the stored row permutations and obtains determinants 1 and 51 modulo 101."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("observation-samples"),
                DeclarationHandle.Create(Prefix + "observationSamples"),
                H("Observation rows and factors"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The rows at common dilation levels zero through twenty-one "
                    + "are evaluated at two in the field of 101 elements. The order proof checks "
                    + "these rows against its observation recurrence. The stored "
                    + "triangular factors give determinant 15 at level twenty-one modulo 101."))),
                DescribeRole.Definition))));
}
