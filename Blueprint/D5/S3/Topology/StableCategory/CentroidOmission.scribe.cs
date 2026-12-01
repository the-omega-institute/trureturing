using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory;

internal sealed class CentroidOmissionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two supporting vertices at a centroid",
        H("Two supporting vertices at a centroid"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("bounded-distinct-omissions-give-two-supports"),
                DeclarationHandle.Create("D5/S3/Topology/StableCategory/CentroidOmission.exists_two_vertices_meeting_centroid_branches"),
                H("One chosen vertex persists outside a single branch"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/mosqueraloistanaka2026stablecategory")),
                Blocks(Paragraph(Text("Count each centre vertex only once in the omission set of a branch. Fewer than twice as many incidences as centre vertices gives a vertex omitted in at most one branch. The common support of that branch supplies the other vertex. The Library derives the rank threshold and constructs a sharp PL ball."))),
                DescribeRole.Theorem))));
}
