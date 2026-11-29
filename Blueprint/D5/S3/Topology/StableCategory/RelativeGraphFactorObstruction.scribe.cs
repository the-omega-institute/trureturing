using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory;

internal sealed class RelativeGraphFactorObstructionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/StableCategory/RelativeGraphFactorObstruction";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Graph factor obstruction in a retracting neighborhood",
        H("Graph factor obstruction in a retracting neighborhood"),
        Blocks(
            DescribeDeclaration("retracting-neighborhood-injective-endpoint",
                "injective_endpoint_of_retracting_neighborhood",
                "A retracting neighborhood forces injective endpoints",
                "Assume the ambient incident-maximal-face criterion and a full radius-one neighborhood. "
                + "At the chosen subdivision depth, the neighborhood retracts to the base, which "
                + "satisfies the criterion in itself. The ambient criterion fixes the original vertices. "
                + "The walk bound and subdivision of the full neighborhood keep every row "
                + "in that neighborhood. Its retraction turns the chain into a self-chain "
                + "of the rigid subdivided base, where the endpoint fixes all vertices."),
            DescribeDeclaration("graph-factor-preserves-face-cardinality",
                "no_graph_factor_of_injective_endpoint",
                "An injective endpoint through a graph has source dimension at most one",
                "The first map of the factorization is injective. The image of each face "
                + "has the same cardinality as the face and is contained in the graph."))));

    private static DocumentBlock DescribeDeclaration(string id, string declaration,
        string title, string explanation) => Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create($"{Module}.{declaration}"),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/Topology/mosqueraloistanaka2026stablecategory")),
            Blocks(Paragraph(Text(explanation))),
            DescribeRole.Theorem);
}
