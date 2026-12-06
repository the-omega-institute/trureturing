using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.QuantumChannels.FockAttenuator;

internal sealed class ThermalSingleRailDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/QuantumChannels/FockAttenuator/ThermalSingleRail.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Does attenuation and thermal noise preserve reference coherence in the vacuum and one-quantum encoding?",
        H("Resolved occupation measurement"),
        Blocks(
            Describe.Lean(DescribeId.Create("coefficients"), DeclarationHandle.Create(Module + "coefficients"),
                H("Population and coherence of one block"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "After partial transpose in the reference qubit, pair reference zero at occupation m+1 with reference one at occupation m. Scale every block by twice the amplifier gain. The two real diagonals derive from the vacuum and one-quantum inputs. The off-diagonal coefficient retains the calibrated input coherence."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("quadratic"), DeclarationHandle.Create(Module + "quadratic"),
                H("An adjacent occupation block"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "The three coefficients define a real symmetric quadratic form. The expectation of a complex vector is the sum of the forms on its real and imaginary parts."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("classification"), DeclarationHandle.Create(Module + "classification"),
                H("Threshold in every finite window"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Let eta be the power transmission, n the added received vacuum occupation, and visibility a signed real coherence amplitude of modulus at most one. A finite collection of adjacent occupation blocks starting at m=0 has a negative direction exactly when visibility squared times eta exceeds n times (1+n-eta).")),
                    Paragraph(Text("The determinant of each block is a nonnegative prefactor times a linear expression in m. Its slope is nonnegative when the input visibility has modulus at most one. At zero added occupation the prefactor vanishes at positive m. The lowest block therefore detects negativity of any such window."))), DescribeRole.Theorem))));
}
