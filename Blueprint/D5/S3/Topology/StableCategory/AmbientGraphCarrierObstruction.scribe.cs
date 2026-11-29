using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory;

internal sealed class AmbientGraphCarrierObstructionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/StableCategory/AmbientGraphCarrierObstruction";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Homologous routes obstruct ambient graph factors",
        H("Homologous routes obstruct ambient graph factors"),
        Blocks(
            Theorem("exact-sides-identify-route-integrals",
                "same_closed_integrals_of_exact_sides",
                "Exact subcomplexes identify the integrals of two routes",
                "The restrictions of a closed cochain have potentials on the two full "
                + "subcomplexes. The integral along the connecting walk is the same "
                + "difference of potentials on each side. This identifies the total "
                + "integrals of the two routes with common endpoints."),
            Theorem("homologous-routes-obstruct-graph-factors",
                "no_graph_factor_on_homologous_routes",
                "A support condition obstructs a graph factor on three homologous routes",
                "Every triangle collapses under a map to a graph, so each symmetric "
                + "edge weight with zero diagonal pulls back to a closed cochain. "
                + "A cut in the carrier of the first route gives integral one. "
                + "Restricting the weight successively to the two other route carriers "
                + "preserves that integral. The common carrier misses the cut, "
                + "so the restricted weight vanishes."))));

    private static DocumentBlock Theorem(string id, string declaration,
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
