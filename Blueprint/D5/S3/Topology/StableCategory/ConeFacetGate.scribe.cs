using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory;

internal sealed class ConeFacetGateDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Relative folds across several facets",
        H("Relative folds across several facets"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("minimal-missing-faces-are-bounded-by-the-facet-count"),
                DeclarationHandle.Create("D5/S3/Topology/StableCategory/ConeFacetGate.exists_minimal_facet_obstruction"),
                H("A missing trace has a minimal obstruction of bounded size"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/trureturing2026trianglefreedualblocks")),
                Blocks(Paragraph(Text("Choose one missing vertex per gate and then minimize the resulting obstruction by cardinality. The gate supports cover every vertex, so a singleton cannot be an obstruction."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("marked-minimal-faces-give-a-relative-fold"),
                DeclarationHandle.Create("D5/S3/Topology/StableCategory/ConeFacetGate.relative_fence_of_marked_facet_obstructions"),
                H("Marked minimal faces give a relative fold"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/trureturing2026trianglefreedualblocks")),
                Blocks(Paragraph(Text("The trimmed cone still admits insertion of its apex. Its surviving trace on the common vertices lies in a retained facet because every minimal missing face there is marked. This gives the relative fence, including for interfaces coming from several dual ridges."))),
                DescribeRole.Theorem))));
}
