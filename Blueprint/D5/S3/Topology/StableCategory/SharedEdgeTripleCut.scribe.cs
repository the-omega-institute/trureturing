using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory;

internal sealed class SharedEdgeTripleCutDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cutting six cycles using two triples of centres",
        H("Cutting six cycles using two triples of centres"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("two-shared-edge-triples-force-a-single-ridge-or-five-centres"),
                DeclarationHandle.Create("D5/S3/Topology/StableCategory/SharedEdgeTripleCut.exists_common_vertex_or_single_ridge_of_shared_edge_triples"),
                H("Two triples sharing edges give a one-ridge partition or five centres through one vertex"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/trureturing2026trianglefreedualblocks")),
                Blocks(Paragraph(Text("Two common edges meeting at a vertex put that vertex in the union of the two triples. If the triples share two centres, the common edges coincide and a crossing adjacency supplies a fifth centre. Disjoint common edges force the triples to partition the six centres, and every crossing overlap uses their union as the ridge. The Library uses the single-ridge interface to extend an arbitrary binary colouring of an entering facet."))),
                DescribeRole.Theorem))));
}
