using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory;

internal sealed class MarkedBarycenterDeletionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Deleting barycentres of marked faces",
        H("Deleting barycentres of marked faces"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("replacement-by-the-unique-facet-is-contiguous"),
                DeclarationHandle.Create("D5/S3/Topology/StableCategory/MarkedBarycenterDeletion.replaceMarked_spec"),
                H("Replacement by the unique facet is contiguous to the identity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/trureturing2026trianglefreedualblocks")),
                Blocks(Paragraph(Text("Every face in a flag containing a mark lies below that mark's unique facet. All replacements in the flag therefore adjoin the same face. The map lands in the induced deletion and fixes its vertices."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("the-deletion-inclusion-stays-noncategorical"),
                DeclarationHandle.Create("D5/S3/Topology/StableCategory/MarkedBarycenterDeletion.iteratedDeletion_not_categorical"),
                H("The deletion inclusion stays noncategorical under subdivision"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/trureturing2026trianglefreedualblocks")),
                Blocks(Paragraph(Text("Subdivision transports the contiguity from the identity to the replacement. A contraction of the induced deletion would contract the ambient identity, contradicting rigidity at two distinct original vertices."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("six-opposite-tip-marks-give-an-explicit-obstruction"),
                DeclarationHandle.Create("D5/S3/Topology/StableCategory/MarkedBarycenterDeletion.cappedCycleSix_deletion_not_categorical"),
                H("Six opposite-tip marks give an explicit obstruction"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/trureturing2026trianglefreedualblocks")),
                Blocks(Paragraph(Text("The twelve listed facets separate every pair of vertices and give each opposite-tip edge a unique cofacet. The resulting avoiding inclusion stays noncategorical at every further ordinary subdivision."))),
                DescribeRole.Theorem))));
}
