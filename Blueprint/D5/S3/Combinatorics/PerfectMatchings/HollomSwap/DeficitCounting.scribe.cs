using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.PerfectMatchings.HollomSwap;

internal sealed class HollomSwapDeficitCountingDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/PerfectMatchings/HollomSwap/DeficitCounting.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Deficit-colour incidence in balanced hosts", H("Deficit-colour incidence in balanced hosts"),
        Blocks(
            Paragraph(Text("At score two no deficit-coloured cross-edge meets a surplus block. Each alternate pairing involving a deficit block has at most one deficit-coloured edge. Counting the ordered incidences of deficit edges excludes score two at three colours.")),
            Node("balanced-upper", "Balanced upper", "balanced_upper",
                "For positive n and a finite host with twice n times the palette size many vertices, if each colour has n times the number of vertices minus one host edges, every strict perfect matching has score at most zero for palettes of size at most three and at most two otherwise.", DescribeRole.Theorem)),
        []));

    private static DocumentBlock Node(string id, string title, string declaration,
        string prose, DescribeRole role) => Describe.Lean(
        DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
        StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
        Blocks(Paragraph(Text(prose))), role);
}
