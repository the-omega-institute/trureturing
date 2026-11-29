using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory.FacetIntersections;

internal sealed class ForestCompressionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/StableCategory/FacetIntersections/ForestCompression";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two categorical sets from forest facet intersections",
        H("Two categorical sets from forest facet intersections"),
        Blocks(
            Theorem("forest-compression", "exists_height_two_retract",
                "A forest with connected maximal traces retracts to height two",
                "Choose a nonisolated leaf. First send a maximal point with singleton trace "
                + "at the leaf to that leaf. The only neighbor then gives a comparable "
                + "retraction of the leaf, and the surviving traces stay connected."),
            Theorem("forest-facet-two-cover", "has_stable_two_cover_of_forest_facet_intersections",
                "Forest facet intersections give a stable categorical two-cover",
                "Colour faces by the size of the intersection of their containing facets. "
                + "On the large region, retract through the forest of proper intersections. "
                + "The small region also factors through an order of height at most two."))));

    private static DocumentBlock Theorem(string id, string declaration,
        string title, string explanation) => Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create($"{Module}.{declaration}"),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/Topology/trureturing2026stablecategoryfacetintersections")),
            Blocks(Paragraph(Text(explanation))),
            DescribeRole.Theorem);
}
