using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.QuantumChannels.CyclicPauli;

internal sealed class CyclicNegativeQubitPositivityDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicNegativeQubitPositivity.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A circular triplet direction determines the negative endpoint of the cyclic Pauli qubit positivity interval.",
        H("Signed cyclic qubit amplification"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("negative-cyclic-choi-floor"),
                DeclarationHandle.Create(Owner + "negative_normalizedChoi_rank_two_floor"),
                H("The sharp negative-ray Choi bound for rank-two tests"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Factor the test through an orthonormal basis of its adjoint range. " +
                    "The singlet overlap, triplet trace and triplet skew estimates use the same basis."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("negative-cyclic-choi-attainer"),
                DeclarationHandle.Create(Owner + "negative_choi_witness_unit"),
                H("A circular rank-two attainer"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The test combines the singlet coordinate with a projector onto a circular triplet line. " +
                    "Unitary transport and Frobenius normalization give the physical test."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("negative-cyclic-qubit-cutoff"),
                DeclarationHandle.Create(Owner + "negative_qubit_amplification_iff"),
                H("The exact negative-ray cutoff for a qubit reference"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The rank-two Choi criterion transfers the bound and its attainer to all positive semidefinite inputs."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("signed-cyclic-qubit-interval"),
                DeclarationHandle.Create(Owner + "cyclic_qubit_amplification_signed_iff"),
                H("The closed signed positivity interval for a qubit reference"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Join the negative and nonnegative cutoffs in the calibrated cyclic frame. " +
                    "At each endpoint the corresponding unit rank-two witness has zero Choi pairing."))),
                DescribeRole.Theorem))));
}
