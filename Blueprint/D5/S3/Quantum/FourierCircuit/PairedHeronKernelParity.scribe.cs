using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;

internal sealed class PairedHeronKernelParityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Paired Heron constraints force raw site symmetry from stable kernel lines",
        H("Paired Heron constraints force raw site symmetry from stable kernel lines"), Blocks(
            Describe.Lean(DescribeId.Create("actual-triple-forces-swap"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/PairedHeronKernelParity.actual_triple_forces_swap"),
                H("The two matched raw-site tests force exact simultaneous double transposition symmetry"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The paired Heron tests prevent a nonzero parity kernel from being supported on only one matched site pair. Contracting its two nonzero coordinates against the actual kernel equations then kills both off-parity components. This derives symmetry of the literal raw Gram triple; it does not assume commutation, prove kernel parity-stability from unrestricted Born data, or settle dimension-six MUBs."))), DescribeRole.Theorem))));
}
