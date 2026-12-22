using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances;

internal sealed class PrizmicOrder42WitnessDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42Witness.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An explicit connected simple cubic graph on forty-two vertices has diameter 5 and Wiener index 2783.",
        H("Exact cubic order-42 witness"),
        Blocks(
            Node("graph", "Witness graph", "witness", "The witness uses the supplied graph6 adjacency lists on Fin 42. Each list contains three distinct neighbors, excludes its vertex, and satisfies adjacency symmetry.", DescribeRole.Definition),
            Node("class", "Witness class membership", "witness_in_class", "The witness is connected and cubic.", DescribeRole.Theorem),
            Node("diameter", "Witness diameter", "witness_diam", "The largest shortest-path distance in the witness is 5.", DescribeRole.Theorem),
            Node("wiener", "Witness Wiener index", "witness_wiener", "The distance certificate checks the zero labels, the one-step edge bound, and the existence of a step decreasing each positive label. The resulting shortest-path distances sum to 2783 over unordered pairs.", DescribeRole.Theorem)),
        []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        DescribeRole role) => Describe.Lean(
        DescribeId.Create("prizmic-order42-witness-" + id),
        DeclarationHandle.Create(Prefix + declaration), H(title),
        StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
        Blocks(Paragraph(Text(prose))), role);
}
