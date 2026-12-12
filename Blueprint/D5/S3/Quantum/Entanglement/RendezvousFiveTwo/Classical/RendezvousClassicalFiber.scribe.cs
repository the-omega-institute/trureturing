using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical;

internal sealed class RendezvousClassicalFiberDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/RendezvousClassicalFiber.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sixteen-vertex parity class with distance-four adjacency and distance-two moves.",
        H("The sixteen-vertex parity class with distance-four adjacency and distance-two moves."),
        Blocks(
            Node("v", "V", "The sixteen low-bit addresses in either parity class of five-bit vertices.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("adjacent", "adjacent", "A distance-four pair in a parity class. The fifth coordinate is determined by parity and the first four bits.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("legal", "legal", "A destination is allowed when the input and destination differ in exactly two of the five reconstructed coordinates.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("winpairs", "winPairs", "The ordered adjacent input pairs whose legal deterministic tables choose the same destination.", DescribeRole.Definition, AssessedProvenance.FromRepo()))));

    private static DocumentBlock Node(string id, string declaration, string description,
        DescribeRole role, AssessedProvenance provenance) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(declaration), StatementSource.WithoutFormula(), provenance,
            Blocks(Paragraph(Text(description))), role);
}
