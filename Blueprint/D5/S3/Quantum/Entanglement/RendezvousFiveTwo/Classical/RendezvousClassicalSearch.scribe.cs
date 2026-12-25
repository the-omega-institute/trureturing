using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical;

internal sealed class RendezvousClassicalSearchDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/RendezvousClassicalSearch.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sound best-response upper bounds by replaying proposed finite search trees.",
        H("Sound best-response upper bounds by replaying proposed finite search trees."),
        Blocks(
            Node("rows", "Rows", "A list of Alice rows, each with candidate destinations whose entries are Bob input and required destination pairs.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("bestresponse", "bestResponse", "Sum the maximum number of compatible hits per Alice row against a fixed Bob table.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("le-rowmax", "le_rowMax", "Every member weight is bounded by the maximum weight on its row.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("sum-le-of-mem", "sum_le_of_mem", "Pointwise inequalities on list members imply the corresponding sum inequality.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("hint", "Hint", "A proposed finite search tree. A missing child is checked as a leaf.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("replay", "replay", "Check all allowed Bob destinations at each proposed split. Every leaf must satisfy the sum of the row maxima bound.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("replay-sound", "replay_sound", "For any lawful Boolean equality, any permitted Bob table, any replay fuel and rows, a successful replay bounds the best-response count by the supplied budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()))));

    private static DocumentBlock Node(string id, string declaration, string description,
        DescribeRole role, AssessedProvenance provenance) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(declaration), StatementSource.WithoutFormula(), provenance,
            Blocks(Paragraph(Text(description))), role);
}
