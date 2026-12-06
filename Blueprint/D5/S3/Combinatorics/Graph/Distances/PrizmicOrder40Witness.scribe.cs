using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances;

internal sealed class PrizmicOrder40WitnessDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/Combinatorics/Graph/Distances/PrizmicOrder40Witness.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An explicit connected simple cubic graph on forty vertices has diameter 5 and Wiener index 2474.",
        H("Exact cubic order-40 witness"),
        Blocks(
            Node("edges", "Witness edge list", "witnessEdges", "The witness is represented by its 60 label-ordered edges on Fin 40.", DescribeRole.Definition),
            Node("graph", "Witness graph", "witness", "The witness graph has the explicit adjacency relation and is loopless and symmetric.", DescribeRole.Definition),
            Node("adjacency", "Witness adjacency characterization", "witness_adj_iff", "Adjacency in the witness is equivalent to membership in either orientation of the explicit edge list.", DescribeRole.Theorem),
            Node("class", "Witness class membership", "witness_in_class", "The witness is connected and cubic.", DescribeRole.Theorem),
            Node("diameter", "Witness diameter", "witness_diam", "The largest shortest-path distance in the witness is 5.", DescribeRole.Theorem),
            Node("wiener", "Witness Wiener index", "witness_wiener", "The unordered shortest-path sum of the witness is exactly 2474.", DescribeRole.Theorem)),
        []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        DescribeRole role) => Describe.Lean(
        DescribeId.Create("prizmic-order40-witness-" + id),
        DeclarationHandle.Create(Prefix + declaration), H(title),
        StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
        Blocks(Paragraph(Text(prose))), role);
}
