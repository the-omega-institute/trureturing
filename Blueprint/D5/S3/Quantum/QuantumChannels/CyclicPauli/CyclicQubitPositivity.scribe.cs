using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.QuantumChannels.CyclicPauli;

internal sealed class CyclicQubitPositivityDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicQubitPositivity.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The cyclic Pauli double commutator has an exact positivity threshold with a qubit reference.",
        H("Sharp cyclic qubit amplification"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("sharp-normalized-choi-floor"),
                DeclarationHandle.Create(Owner + "sharp_normalizedChoi_floor"),
                H("The lowest unit-norm rank-two pairing at nonnegative amplitude"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Compress to the orthogonal complement of the right kernel of the test matrix. " +
                    "The weighted dual vector depends on the overlap of that support with the singlet. " +
                    "A square remainder in the overlap gives the uniform bound for ranks zero, one and two."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cyclic-qubit-amplification"),
                DeclarationHandle.Create(Owner + "cyclic_qubit_amplification_iff"),
                H("The exact positivity interval for a qubit reference"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For nonnegative amplitude, positivity on the whole cone holds precisely up to the sharp cutoff. " +
                    "The exact rank-two pairing reaches zero at the cutoff. Above it a pure input produces a negative test value."))),
                DescribeRole.Theorem))));
}
