using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.HopfTransport;

internal sealed class PauliCouplingUniformBellDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Signed Pauli preparations and a uniform Bell difference experiment share one calibration table.",
        H("A common Pauli table for a fixed two-qubit channel"),
        Blocks(
            Describe.Lean(DescribeId.Create("pauli-uniform-bell-common-table"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingUniformBell.universal_pauli_calibration"),
                H("One normalized table matches all the measured quantities"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix a completely positive trace-preserving two-qubit channel. For each " +
                        "nonidentity axis, balance the positive and negative Pauli eigenstate " +
                        "preparations and multiply the output sign by its preparation sign. " +
                        "Choose the two signs independently for a product measurement. For the " +
                        "identity axis, prepare the maximally mixed qubit and use the constant " +
                        "score one.")),
                    Paragraph(Text(
                        "A nonnegative table on the sixteen pairs of Pauli labels has total mass " +
                        "one. Its marginals give the two local laws obtained by inverse Pauli " +
                        "transformation, and its sixteen product-character means match the signed " +
                        "measurements. Its XOR marginal is the observed input-output XOR law " +
                        "when the four Bell states are prepared equiprobably and measured in " +
                        "the same singlet-relative basis.")),
                    Paragraph(Text(
                        "The diagonal of the Pauli process matrix supplies the joint table. " +
                        "The signed input sum isolates each diagonal transfer coefficient. " +
                        "Each Fourier coefficient of the Bell difference law uses the same " +
                        "diagonal transfer coefficient for a repeated Pauli axis. The singlet " +
                        "sign occurs at preparation and measurement and its square is one."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pauli-explicit-operational-process-table"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingUniformBell.operational_pauli_process_table"),
                H("The process diagonal is the same joint table"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Use the actual diagonal of the Pauli process matrix, indexed by the "
                    + "two local Pauli labels. This table is nonnegative and normalized, "
                    + "has the two signed-readout marginals and all the measured Pauli "
                    + "coefficients, and has the measured XOR law for uniform Bell inputs. "
                    + "Using the explicit table relates its entries to Kraus coefficients."))),
                DescribeRole.Theorem)),
        []));
}
