using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics;

internal sealed class ClosedBusLowFrequencyDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Dynamics/ClosedBusLowFrequency.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How large can the force–displacement phase be for a closed harmonic response?",
        H("Low-frequency bound in orthonormal sine coordinates"),
        Blocks(
            Node("force", "force", "External force", "For the normalized oscillator on the unit interval, the nth displacement coefficient aₙ gives force coefficient (r−n²)aₙ after division by π². Here r=(ωT/π)². The odd and even positive harmonics are held separately.", DescribeRole.Definition),
            Node("energy", "energy", "Force budget", "For each finite truncation the sum of squared normalized force coefficients is the force energy in these spectral coordinates.", DescribeRole.Definition),
            Node("phase", "crossPhase", "Symmetric phase readout", "Sum the force of the first branch times the displacement of the second on each sine harmonic. The real diagonal multiplier makes this scalar symmetric in the two response sequences.", DescribeRole.Definition),
            Node("velocity", "velocity", "Endpoint closure", "The odd and even weighted coefficient sums both converge to zero. For a Fourier sine displacement with the corresponding endpoint derivative expansion, these two conditions enforce zero velocities at both endpoints. The displacement vanishes there already.", DescribeRole.Definition),
            Node("result", "closed_cross_phase", "Closed low-frequency response", "For arbitrary real coefficient sequences with both velocity limits zero, suppose the force energy sums converge to A and B, and the force–displacement sum converges to P. In the full band 0 ≤ r ≤ 9/4 the inequality is 16P² ≤ AB. The leading harmonic in each parity is eliminated using closure. Positive telescoping weights and Cauchy–Schwarz control the remaining signed quadratic terms. Every finite approximation is closed by correcting its lowest harmonic; the correction tends to zero, allowing the two force energies and phase to pass to their specified limits. Polarization and real rescaling yield the geometric-mean bound, including zero energies. Relating a time-domain forcing to these coefficients by Parseval, restoring T²/π², and combining higher frequency bands belong to the separate time-domain argument.", DescribeRole.Theorem))));

    private static DocumentBlock Node(string id, string name, string title, string explanation, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), role);
}
