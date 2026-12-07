using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph;

internal sealed class TwinGraphModelDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Pair-difference eigenvectors",
        H("Pair-difference eigenvectors"),
        Blocks(Describe.Lean(
            DescribeId.Create("pair-difference-eigenvector"),
            DeclarationHandle.Create("D5/S3/Combinatorics/SpectralGraph/TwinGraphModel.lapMatrix_mulVec_pairDifference"),
            H("Pair-difference eigenvectors"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/LinearAlgebra/aguilar2020strongly")),
            Blocks(Paragraph(Text(
                "Doubling a base graph gives two copies of each vertex and four links for each base "
                + "edge. An apex sees just the two root copies. An optional internal edge is allowed "
                + "outside the root pair. At every vertex outside a pair the two adjacency contributions "
                + "cancel. The eigenvalue is twice the base degree plus the apex indicator and twice the "
                + "internal-edge indicator."))),
            DescribeRole.Theorem))));
}
