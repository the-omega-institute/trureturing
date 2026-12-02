using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory;

internal sealed class RelativeOriginalRigidityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Relative rigidity under ordinary subdivision",
        H("Relative rigidity under ordinary subdivision"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("relative-chain-fixes-originals"),
                DeclarationHandle.Create("D5/S3/Topology/StableCategory/RelativeOriginalRigidity.relative_chain_fixes_original_vertices"),
                H("Pinned vertices preserve the first-move criterion"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/mosqueraloistanaka2026stablecategory")),
                Blocks(Paragraph(Text("If each unpinned original vertex is the unique admissible image on its incident maximal faces, the first-step rigidity criterion propagates at every ordinary subdivision depth. At the pinned vertices the hypothesis fixes the images throughout."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("five-vertex-relative-fold-obstruction"),
                DeclarationHandle.Create("D5/S3/Topology/StableCategory/RelativeOriginalRigidity.no_fold_onto_facet_124"),
                H("A five-triangle disk obstructs a relative fold"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/mosqueraloistanaka2026stablecategory")),
                Blocks(Paragraph(Text("The outside vertices 0 and 3 have singleton intersections of their incident facets. A common-depth contiguity chain starting at identity and fixing the original vertices of triangle 124 therefore cannot have image in that triangle's subdivision."))),
                DescribeRole.Theorem))));
}
