using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Forts;

internal sealed class MojallalBaseRankDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/mojallal2026two");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two induced rooted branches with separated interiors force rank at least fourteen.",
        H("Rank from two rooted branches"),
        Blocks(
            Describe.Lean(DescribeId.Create("embedded-branch-rank"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Forts/MojallalBaseRank.rank_D_ge_fourteen"),
                H("Rank with two embedded branches"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("In a finite simple graph, let two embeddings of the rooted branch preserve "
                        + "and reflect adjacency, with disjoint, nonadjacent interiors across the embeddings. "
                        + "Every real symmetric matrix with exact off-diagonal support on that graph has rank "
                        + "at least fourteen. The branch is the nine-vertex graph in Section 3.1.")),
                    Paragraph(Text("In each branch, split on whether the determinant of the two-by-two block "
                        + "on the first b and c vertices vanishes. Each case gives an invertible seven-by-seven "
                        + "minor with interior rows. Transpose the first minor using symmetry and combine the "
                        + "row and column selections. The lower-left block lies between the two interiors and "
                        + "vanishes, so the combined minor has nonzero determinant."))),
                DescribeRole.Theorem)),
        []));
}
