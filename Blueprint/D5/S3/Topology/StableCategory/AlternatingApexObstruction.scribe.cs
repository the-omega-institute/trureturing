using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory;

internal sealed class AlternatingApexObstructionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The obstruction from alternating exterior contacts",
        H("The obstruction from alternating exterior contacts"),
        Blocks(Describe.Lean(
            DescribeId.Create("six-edge-path-cone-relative-obstruction"),
            DeclarationHandle.Create("D5/S3/Topology/StableCategory/AlternatingApexObstruction.six_edge_path_cone_has_no_relative_point_cover"),
            H("Six alternating edges obstruct a relative two-cover of the cone's points"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/Topology/mosqueraloistanaka2026stablecategory")),
            Blocks(Paragraph(Text("Colour six consecutive path edges alternately and include both endpoints of every assigned edge in its old region. In the cone, the colour receiving the apex can meet exterior paths over at most one of its old components. Its other interior path must lie in the opposite region and joins two distinct components there. An order retraction fixing the prescribed old points cannot join those components."))),
            DescribeRole.Theorem))));
}
