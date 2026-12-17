using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.QuantumChannels.CyclicPauli;

internal sealed class CyclicChoiModelDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicChoiModel.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The cyclic Pauli double commutator has a normalized Choi operator with an explicit singlet and triplet decomposition.",
        H("Calibrated Choi rank tests"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("normalized-rank-test"),
                DeclarationHandle.Create(Owner + "normalized_rank_test"),
                H("Transport to the singlet and triplet frame"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The physical Choi pairing transports by conjugation with a unitary matrix. " +
                    "This preserves the Frobenius norm and carries a matrix of rank at most two to another matrix of rank at most two. " +
                    "The normalized Choi pairing is the norm contribution minus the sector pairing contribution."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("sharp-witness-unit"),
                DeclarationHandle.Create(Owner + "sharpWitness_unit"),
                H("A normalized rank-two test"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The singular support has one tilted singlet and triplet direction and one independent triplet direction. " +
                    "The complex phases fix the two off-diagonal entries in the first block. " +
                    "The construction gives an exact unit test for either calibrated frame."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("amplification-rank-criterion"),
                DeclarationHandle.Create(Owner + "amplify_psd_iff_rank_test"),
                H("Positive semidefinite inputs and Choi tests"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Expanding matrix units writes the amplified image of a pure input as a Choi congruence with normalization factor four. " +
                    "The congruences test exactly the matrices whose rank fits the reference system. " +
                    "Spectral decomposition extends the conclusion to every positive semidefinite input."))),
                DescribeRole.Theorem))));
}
