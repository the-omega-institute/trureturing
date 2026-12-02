using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory;

internal sealed class FacetClusterFoldDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Relative folds from overlaps of facet links",
        H("Relative folds from overlaps of facet links"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("link-cycles-relative-fold"),
                DeclarationHandle.Create("D5/S3/Topology/StableCategory/FacetClusterFold.relative_fence_of_link_cycles"),
                H("Overlapping link cycles supply a relative fold"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/mosqueraloistanaka2026stablecategory")),
                Blocks(Paragraph(Text("In a cluster covered by fewer than d ordered link cycles, each successive overlap along a ridge loses at most one common vertex. A support path crossing the dual cut confines each shared vertex to the separating facet. Sending the remaining cluster vertices to the common vertex gives a fence fixing the retained complex."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("facet-cluster-root-two-cones"),
                DeclarationHandle.Create("D5/S3/Topology/StableCategory/FacetClusterFold.categorical_two_cover_of_root_cones"),
                H("Two root cones give a categorical lower cover of the full complex"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/mosqueraloistanaka2026stablecategory")),
                Blocks(Paragraph(Text("Peel the clusters in reverse order by relative fences and pull back each root cone along the final order map. The pullbacks are lower sets and their contractions finish at the two cone vertices."))),
                DescribeRole.Theorem))));
}
