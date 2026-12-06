using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.RendezvousFiveTwo;

internal sealed class SeparationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Separation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumBounds/wang2026rendezvous");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "At (5,2) the classical optimum is 9/20 and a rational dimension-ten quantum strategy strictly exceeds 469735133247/10^12.",
        H("At (5,2) the classical optimum is 9/20 and a rational dimension-ten quantum strategy strictly exceeds 469735133247/10^12."),
        Blocks(
            Node("result", "result", "Every pair of deterministic response tables has at most 72 wins and some pair achieves exactly 72. The greatest classical value is 9/20 for all input-independent shared-random strategies. The rational dimension-ten strategy has score strictly above 469735133247/10^12, which is strictly greater than 9/20. Its score is at most the quantum supremum, which therefore exceeds 9/20. Every classical correlation has value strictly below this dimension-ten strategy. Every local effect of both measurements has rank one and is idempotent. The result concerns the ordered uniformly weighted game with 160 promised pairs, five coordinates and two-coordinate moves.", DescribeRole.Theorem, AssessedProvenance.FromRepo(Source)))));

    private static DocumentBlock Node(string id, string declaration, string description,
        DescribeRole role, AssessedProvenance provenance) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(declaration), StatementSource.WithoutFormula(), provenance,
            Blocks(Paragraph(Text(description))), role);
}
