using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Forts;

internal sealed class MojallalQuestion61MatrixDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Forts/MojallalQuestion61Matrix.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/mojallal2026two");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every allowed matrix on the seed has rank at least fourteen, and rank adds across the copy blocks.",
        H("Matrix rank on the seed and its copies"),
        Blocks(
            Node("base-rank", "d_rank_lower", "Rank of a matrix on D",
                "Every real symmetric matrix on the seventeen vertices of D with exact off-diagonal "
                + "edge support has rank at least fourteen. The two rooted branches embed into D with "
                + "the same root and separated interiors, so the combined minor applies. This gives "
                + "the lower-bound direction of Proposition 3.3."),
            Node("block-rank", "block_rank", "Rank of the block diagonal matrix",
                "For a family of real square matrices on any finite vertex type with decidable equality, "
                + "indexed by a finite type with decidable equality, the rank of their block diagonal matrix is the sum "
                + "of the block ranks. Multiplication acts within each block, so the full kernel is "
                + "linearly equivalent to the product of the block kernels. Finite-dimensional "
                + "rank–nullity then gives the rank equality.")),
        []));

    private static DocumentBlock Node(string id, string declaration, string title, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
