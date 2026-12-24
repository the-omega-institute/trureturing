using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.QuantumDepth;

internal sealed class EndpointBoundDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/QuantumDepth/EndpointBound";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026quantumdepthquery");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The full endpoint upper bound.", H("The full endpoint upper bound"), Blocks(
            Describe.Lean(DescribeId.Create("quantum-depth-arbitrary-endpoint-strategy-upper"),
                DeclarationHandle.Create(Owner + ".arbitrary_endpoint_strategy_upper"),
                H("Bound for a decision conditioned on the realized endpoint"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At fixed residues the endpoint law is uniform on sixteen pairs. Taking the conditional mean reduces the score to the residue experiment."))),
                DescribeRole.Theorem))));
}
