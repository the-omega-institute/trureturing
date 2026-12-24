using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.PureState;

internal sealed class CubeAntipodeFidelityReadoutDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/PureState/CubeAntipodeFidelityReadout.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026cubefidelity");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Five-copy antipode fidelity on the Bloch sphere",
        H("Five-copy antipode fidelity on the Bloch sphere"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cube-bloch-fidelity"),
                DeclarationHandle.Create(Module + "fiveKraus_bloch_fidelity"),
                H("The exact five-copy antipode fidelity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The signed inverse chart represents every unit Bloch vector, including its separate pole. Trace preservation and a unit-trace Dicke preparation turn the incoming-ray probability into the antipode fidelity. The fidelity is between five eighths and one. It reaches one exactly at the eight vertices and five eighths exactly at the six face normals."))),
                DescribeRole.Theorem))));
}
