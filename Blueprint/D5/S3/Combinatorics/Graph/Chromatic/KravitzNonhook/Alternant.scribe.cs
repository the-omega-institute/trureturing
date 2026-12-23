using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Chromatic.KravitzNonhook;

internal sealed class AlternantDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Alternant";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/kravitz2026epositive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Alternant coefficient of a partition transfer",
        H("Alternant coefficient of a partition transfer"),
        Blocks(
            Describe.Lean(DescribeId.Create("alternant"),
                DeclarationHandle.Create(Owner + ".alternant"),
                H("Alternant determinant"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For an exponent tuple a, take the determinant of the matrix whose entry in row i and column j is xⱼ to the power aᵢ."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("delta"),
                DeclarationHandle.Create(Owner + ".delta"),
                H("Staircase exponents"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At zero-based index i in Fin n, the staircase exponent is n − 1 − i."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("vandermonde"),
                DeclarationHandle.Create(Owner + ".vandermonde"),
                H("Vandermonde determinant"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Take the alternant at the staircase tuple."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("alternant-sum"),
                DeclarationHandle.Create(Owner + ".alternant_sum"),
                H("Determinant expansion of an alternant"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For a tuple a on Fin n, the determinant of the matrix with entries xⱼ raised to aᵢ expands as the sum over permutations σ of sign(σ) times the monomial whose exponents are a composed with σ."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("coeff-vandermonde-chromatic"),
                DeclarationHandle.Create(Owner + ".coeff_vandermonde_chromatic"),
                H("Exact signed coefficient at the shore count"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("With l < r, start with a weakly decreasing natural tuple λ. The positive, weakly decreasing shore-size vector is its transfer from r to l. Assume that λ is constant on the closed transfer interval or that the endpoints are adjacent.")),
                    Paragraph(Text("The coefficient at λ plus the staircase in the product of the Vandermonde and the multipartite chromatic polynomial in n variables is minus (r − l) times the product of the factorials of the shore-size multiplicities. Every contributing permutation is an adjacent swap, and its coloring factor equals the same positive multiplicity."))),
                DescribeRole.Theorem))));
}
