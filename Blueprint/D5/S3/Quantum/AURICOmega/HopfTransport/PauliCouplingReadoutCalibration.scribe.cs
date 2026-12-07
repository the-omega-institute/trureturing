using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.HopfTransport;

internal sealed class PauliCouplingReadoutCalibrationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Six bounded cross-axis readout differences give an attained total variation bound for Pauli joint tables.",
        H("Sharp calibration of six Pauli readouts"),
        Blocks(
            Describe.Lean(DescribeId.Create("pauli-readout-calibration"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingReadoutCalibration.fixed_readout_sharp"),
                H("Sharp variation bound at equal marginal and XOR distributions"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Two normalized nonnegative tables have the same row, column and XOR distributions. "
                    + "If each of their six cross-axis readouts differs by at most a nonnegative delta, "
                    + "their total variation is at most the smaller of 1 and nine eighths of delta. "
                    + "Fourier inversion expresses the table difference in the six remaining characters. "
                    + "The sum of absolute cell values is convex in the six differences. At the 64 corners "
                    + "of the unit cube its maximum is 36 before dividing by 32. "
                    + "The upper bound is attained at every delta. Both witnesses can have row, column "
                    + "and XOR weights (3, 2, 2, 2)/9. Two disjoint tables in this family have variation 1 "
                    + "and a gap of eight ninths in each cross-axis readout. Interpolation gives every smaller value."))),
                DescribeRole.Theorem)),
        []));
}
