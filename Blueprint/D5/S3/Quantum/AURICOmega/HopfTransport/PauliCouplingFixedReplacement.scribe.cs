using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.HopfTransport;

internal sealed class PauliCouplingFixedReplacementDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A single fixed quantum replacement gives cyclic data outside the shared Pauli model.",
        H("A fixed channel with uniform calibration and an incompatible cyclic record"),
        Blocks(
            Describe.Lean(DescribeId.Create("fixed-replacement-cyclic-separation"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingFixedReplacement.fixed_replacement_cyclic_separation"),
                H("Uniform calibration does not determine the three cyclic expectations"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The fixed channel sends any input matrix to its trace times the rank-one "
                        + "density matrix of the vector (1, −1, i, i)/2 in the product basis. "
                        + "For every trace-one input the two output marginals are each the "
                        + "maximally mixed qubit, and the four standard Bell outcomes in the "
                        + "shared Pauli frame have equal probability.")),
                    Paragraph(Text(
                        "For the three forward cyclic settings, input each chosen positive "
                        + "Pauli eigenstate and then read the product of the same axes. The "
                        + "resulting means are 1, 1, and −1. Following the uniform compatibility "
                        + "theorem, the least common absolute correction compatible with a "
                        + "shared classical Pauli table is two thirds, and it is attained.")),
                    Paragraph(Text(
                        "The construction uses the finite preparation channel with the same "
                        + "output state for every computational basis input. The local, Bell "
                        + "and cyclic measurements act on the actual output of this channel."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("fixed-replacement-no-shared-table"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingFixedReplacement.no_shared_table"),
                H("No common Pauli table realizes the exact record"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The refuted claim asks for a nonnegative joint Pauli table with the "
                        + "three uniform calibrations and the actual cyclic means of the fixed "
                        + "channel. Any such exact table would realize the record at zero error, "
                        + "contradicting the attained two-thirds lower bound."))),
                DescribeRole.Theorem)),
        []));
}
