using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix;

internal sealed class MinorIdealDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/LinearAlgebra/Matrix/MinorIdeal.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/axiommath2026minorideals");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The minor ideals of a block diagonal matrix satisfy the antidiagonal product convolution over every commutative ring.",
        H("Minor ideals of block diagonal matrices"),
        Blocks(
            Paragraph(Text("The ideal statements use any commutative ring, including the zero ring; the entry and selection identities use only a type with a zero element. Each diagonal block has independent row and column types, which may be empty or infinite. All minor sizes are natural numbers, including zero. Selection maps may repeat indices and need not preserve any order. No ambient finiteness or nontriviality condition is imposed.")),
            Node("minorIdeal_fromBlocks_le", "Every block minor belongs to the sum", DescribeRole.Lemma,
                "For every A1, A2 and natural number r, minorIdeal of the block diagonal matrix at r is contained in the antidiagonal sum of products of the two block minor ideals.",
                "It suffices to check a generating determinant. Unequal occupancy makes it zero. Equal left occupancy implies equal complementary occupancy because both partitions have total size r. The balanced determinant then belongs to the corresponding product summand."),
            Node("minorIdeal_fromBlocks", "Block diagonal minor ideal convolution", DescribeRole.Theorem,
                "For every commutative ring R, arbitrary row and column types l1, o1, l2, o2, matrices A1 on l1 by o1 and A2 on l2 by o2 with entries in R, and every natural number r, minorIdeal of Matrix.fromBlocks A1 0 0 A2 at r equals the sum over all pairs p in Finset.antidiagonal r of minorIdeal A1 p.1 times minorIdeal A2 p.2. Equality, multiplication and summation are in Ideal R. The ideal definition uses all selection maps from Fin of the minor size, including noninjective maps.",
                "The two ideal inclusions prove equality. The generating-minor construction and the occupancy argument apply also to empty selected blocks and size zero. The mathematical reference is Stacks Project Tag 07Z7, part (4); the Lean source cited here belongs to the AI-authored StacksFrontier collection."))));

    private static DocumentBlock Node(string name, string heading, DescribeRole role,
        string statement, string? proof = null) => Describe.Lean(
            DescribeId.Create("minor-ideal-" + name.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Prefix + name), H(heading),
            StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
            proof is null ? Blocks(Paragraph(Text(statement)))
                : Blocks(Paragraph(Text(statement)), Paragraph(Text(proof))), role);
}
