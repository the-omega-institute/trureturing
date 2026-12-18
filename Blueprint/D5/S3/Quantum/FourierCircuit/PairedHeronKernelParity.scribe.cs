using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;

internal sealed class PairedHeronKernelParityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Paired Heron constraints force raw site symmetry from stable kernel lines",
        H("Paired Heron constraints force raw site symmetry from stable kernel lines"), Blocks(
            Describe.Lean(DescribeId.Create("actual-triple-forces-swap"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/PairedHeronKernelParity.actual_triple_forces_swap"),
                H("Paired Heron tests force simultaneous site symmetry when each sector has a fixed-parity kernel vector"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each sector is a symmetric unit-diagonal matrix with a nonzero kernel vector of one of the two fixed parities. The shared tests on the two matched site pairs prevent that vector from being supported on only one pair. The kernel equations on both pairs then force the off-parity entries to vanish, yielding symmetry of all three raw matrices."))), DescribeRole.Theorem))));
}
