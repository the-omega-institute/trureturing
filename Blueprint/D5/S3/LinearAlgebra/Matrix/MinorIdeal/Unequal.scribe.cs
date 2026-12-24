using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix.MinorIdeal;

internal sealed class UnequalDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/LinearAlgebra/Matrix/MinorIdeal/Unequal.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/axiommath2026minorideals");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The minor ideals of a block diagonal matrix satisfy the antidiagonal product convolution over every commutative ring.",
        H("Minor ideals: unequal block identities"),
        Blocks(
            Paragraph(Text("The ideal statements use any commutative ring, including the zero ring; the entry and selection identities use only a type with a zero element. Each diagonal block has independent row and column types, which may be empty or infinite. All minor sizes are natural numbers, including zero. Selection maps may repeat indices and need not preserve any order. No ambient finiteness or nontriviality condition is imposed.")),
            Node("minorIdeal_fromBlocks_le_neCase", "Unequal occupancy forces vanishing", DescribeRole.Lemma,
                "For every A1, A2, natural number r and arbitrary selection maps f and g from Fin r, if the number of left-selected rows differs from the number of left-selected columns, the selected determinant of the block diagonal matrix is zero.",
                "Expand the determinant over permutations. A nonzero permutation product would force the row and column block labels to agree at each matched position, since a mismatch gives a zero factor. Restricting that permutation to the left-selected fibers gives an equivalence between fibers of unequal cardinality, a contradiction. This argument does not require the coefficient ring to be a domain."))));

    private static DocumentBlock Node(string name, string heading, DescribeRole role,
        string statement, string? proof = null) => Describe.Lean(
            DescribeId.Create("minor-ideal-" + name.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Prefix + name), H(heading),
            StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
            proof is null ? Blocks(Paragraph(Text(statement)))
                : Blocks(Paragraph(Text(statement)), Paragraph(Text(proof))), role);
}
