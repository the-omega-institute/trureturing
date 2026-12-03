using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class CoordinateNormalProbeEnergyDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Three coordinate probes give the isotropic energy of a registered normal return.",
        H("Coordinate probe energies of a registered normal return"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("coordinate-normal-probe-energy"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/CoordinateNormalProbeEnergy.coordinate_normal_probe_energy"),
                H("The coordinate probe energies are an explicit quadratic form"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The commutators with the first two imaginary coordinate units drop the corresponding parallel components. "
                        + "Their squared lengths sum to four times the imaginary coordinate energy with the third component counted twice."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("registered-coordinate-normal-probe-energy"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/CoordinateNormalProbeEnergy.registered_coordinate_normal_probe_energy"),
                H("The same remainder determines the two- and three-probe energies"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Subtract the norm-scaled input from each registered ambient return. "
                        + "Each remaining quaternion is the product of the initial normal, the probe's commutator with the shared remainder, the conjugate right product, and the squared guard.")),
                    Paragraph(Text("Multiplicativity of the squared norm extracts those scale factors. "
                        + "The sum for two probes weights the third imaginary coordinate twice. With all three probes each imaginary coordinate receives the same weight."))),
                DescribeRole.Theorem))));
}
