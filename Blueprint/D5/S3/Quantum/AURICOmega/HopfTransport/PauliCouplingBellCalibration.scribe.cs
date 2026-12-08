using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.HopfTransport;

internal sealed class PauliCouplingBellCalibrationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The same correlated phase channel under two operational Bell calibrations.",
        H("Bell calibration and the sharp shared Pauli tolerance"),
        Blocks(
            Describe.Lean(DescribeId.Create("correlated-phase-bell-calibration"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingBellCalibration.correlated_phase_bell_calibration"),
                H("Calibration of the noisy correlated phase channel"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Each use of the channel applies the same one-qubit phase gate on both "
                        + "qubits or its adjoint on both qubits, with equal weights. The channel "
                        + "also applies complete depolarization at a fixed weight between zero "
                        + "and one. The two local Pauli laws coincide and both cyclic signed "
                        + "records are zero.")),
                    Paragraph(Text(
                        "A singlet input gives the identity Bell label before depolarization. "
                        + "A nonnegative joint table with that raw calibration must spend part "
                        + "of the XOR mass on the labels outside the identity and Z class. "
                        + "The remaining mass bounds the obstructing cycle sign. Explicit "
                        + "tables attain the least coordinatewise correction max(0, 1−2ε).")),
                    Paragraph(Text(
                        "When each Bell input is chosen with probability one quarter and the "
                        + "score is the XOR of the input and output labels, the ideal branch "
                        + "fixes I and Z and swaps X and Y. The resulting XOR law equals the "
                        + "local law. An independent table on I and Z mixed with the uniform "
                        + "joint table realizes the exact zero record in either direction."))),
                DescribeRole.Theorem)),
        []));
}
