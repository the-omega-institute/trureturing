using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix.MinorIdeal;

internal sealed class BalancedDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/LinearAlgebra/Matrix/MinorIdeal/Balanced.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/axiommath2026minorideals");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The minor ideals of a block diagonal matrix satisfy the antidiagonal product convolution over every commutative ring.",
        H("Minor ideals: balanced block identities"),
        Blocks(
            Paragraph(Text("The ideal statements use any commutative ring, including the zero ring; the entry and selection identities use only a type with a zero element. Each diagonal block has independent row and column types, which may be empty or infinite. All minor sizes are natural numbers, including zero. Selection maps may repeat indices and need not preserve any order. No ambient finiteness or nontriviality condition is imposed.")),
            Node("minorIdeal_fromBlocks_le_eqCase", "Balanced row and column occupancy", DescribeRole.Lemma,
                "For every A1, A2, natural number r and arbitrary row and column selection maps f and g from Fin r, assume the numbers of left-selected rows and columns are equal. Their complementary counts are then equal as well. The selected determinant belongs to the product of the first block minor ideal at the number of left-selected rows and the second block minor ideal at the number of non-left-selected rows.",
                "Partition the selected row and column indices by their block labels and match the two pairs of finite fibers. The resulting matrix has separated block indices. Independent row and column reindexing introduces a permutation sign; its square is one, so ideal membership transfers back to the original determinant."))));

    private static DocumentBlock Node(string name, string heading, DescribeRole role,
        string statement, string? proof = null) => Describe.Lean(
            DescribeId.Create("minor-ideal-" + name.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Prefix + name), H(heading),
            StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
            proof is null ? Blocks(Paragraph(Text(statement)))
                : Blocks(Paragraph(Text(statement)), Paragraph(Text(proof))), role);
}
