using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.RendezvousFiveTwo;

internal sealed class QuantumDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Quantum.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumBounds/wang2026rendezvous");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The dimension-ten rational projective quantum strategy and its certified winning probability.",
        H("The dimension-ten rational projective quantum strategy and its certified winning probability."),
        Blocks(
            Node("belldensity", "bellDensity", "The trace-one projector onto the maximally entangled vector of dimension ten, with entries one tenth between diagonal index pairs and zero elsewhere.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("strategy", "strategy", "A quantum strategy in the published game with two Fin 10 local spaces, a shared maximally entangled state and local measurements by the exact rational column projectors. For odd inputs both parties toggle coordinate 2 before choosing the corresponding even basis.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("rank-one-projectors", "rank_one_projectors", "Every effect of either local measurement is a rank-one idempotent. The QStrategy fields also certify positivity and completeness.", DescribeRole.Theorem, AssessedProvenance.FromRepo(Source)),
            Node("result", "result", "The value of strategy.prob is strictly greater than 469735133247/10^12. The winning probability is the square of the column overlap divided by ten. Each winning probability is bounded below using its integer floor at precision 10^16. Both parity classes have 80 ordered promised inputs and identical winning labels under toggling coordinate 2.", DescribeRole.Theorem, AssessedProvenance.FromRepo(Source)))));

    private static DocumentBlock Node(string id, string declaration, string description,
        DescribeRole role, AssessedProvenance provenance) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(declaration), StatementSource.WithoutFormula(), provenance,
            Blocks(Paragraph(Text(description))), role);
}
