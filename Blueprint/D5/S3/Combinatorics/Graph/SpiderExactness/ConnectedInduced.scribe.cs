using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.SpiderExactness;

internal sealed class SpiderExactConnectedInducedDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/SpiderExactness/ConnectedInduced";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module,
            "Finite connected graphs admit connected induced sets and prefixes.",
            "evidence-not-specified-by-formal-manifest"),
        H("Connected induced subgraphs of prescribed order"),
        Blocks(
            Describe.Lean(DescribeId.Create("connected-induced-order"),
                DeclarationHandle.Create(Module + ".exists_finset_card_induce_connected"),
                H("Connected vertex set of a given size"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every positive k up to the order of a finite connected graph, there is a set of " +
                    "exactly k vertices inducing a connected subgraph. Starting from a single vertex, " +
                    "each proper connected set can be enlarged across an edge leaving it."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("connected-induced-prefix"),
                DeclarationHandle.Create(Module + ".exists_connected_prefix"),
                H("Connected prefix omitting one vertex"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "In a connected graph on n plus one vertices with n positive, there is an injective " +
                    "labeling of n vertices whose induced graph is connected. The one vertex outside the " +
                    "labeling is adjacent to a labeled vertex."))),
                DescribeRole.Theorem)),
        []));
}
