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
                    Paragraph(Text("Let eta be the power transmission in [0,1], n the nonnegative received vacuum occupation, and v the real input coherence amplitude with |v| at most one. For every natural index m, the corresponding block has a negative direction exactly when m=0 or n>0, and n(1+n-eta)+eta m(1-v²)<v² eta.")),
                    Paragraph(Text("For each natural k, the direct sum of the blocks indexed 0 through k has a negative direction exactly when n(1+n-eta)<v² eta. The block determinant has a nonnegative prefactor times an affine expression in m with nonnegative slope. At zero received noise the prefactor vanishes at positive m. A test vector supported at m=0 attains the full window criterion."))), DescribeRole.Theorem))));
}
