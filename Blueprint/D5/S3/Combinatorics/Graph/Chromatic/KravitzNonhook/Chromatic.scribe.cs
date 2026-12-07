using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Chromatic.KravitzNonhook;

internal sealed class ChromaticDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Chromatic";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/kravitz2026epositive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Proper colorings at the shore count",
        H("Proper colorings at the shore count"),
        Blocks(
            Describe.Lean(DescribeId.Create("exponent"),
                DeclarationHandle.Create(Owner + ".exponent"),
                H("Finite-support exponent"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The finitely supported exponent has coordinate f(i) at index i."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("coloring-exponent"),
                DeclarationHandle.Create(Owner + ".coloringExponent"),
                H("Color multiplicities"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("In a proper coloring, the exponent for a color is the number of vertices with that color."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("chromatic"),
                DeclarationHandle.Create(Owner + ".chromatic"),
                H("Proper-coloring polynomial"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For any finite simple graph and palette of n colors, sum one monomial per proper coloring with exponents given by its color multiplicities."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("multiplicity-factor"),
                DeclarationHandle.Create(Owner + ".multiplicityFactor"),
                H("Shore multiplicity factor"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Over the distinct shore sizes d, multiply the factorial of the number of shores of size d."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("exponent-apply"),
                DeclarationHandle.Create(Owner + ".exponent_apply"),
                H("Coordinate of an exponent"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("At any index i, the coordinate of the exponent associated to f is f(i)."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("chromatic-multipartite"),
                DeclarationHandle.Create(Owner + ".chromatic_multipartite"),
                H("Chromatic polynomial at the shore count"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Take a positive shore-size vector on Fin n and join vertices in distinct shores. In n colors, each proper coloring assigns a distinct color to each shore and is constant on the shore. The chromatic polynomial is the sum over permutations of the shore sizes of the corresponding monomials, counting each permutation once."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matching-count"),
                DeclarationHandle.Create(Owner + ".matching_count"),
                H("Multiplicity of a shore exponent vector"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For any permutation of the shore-size vector, the number of permutations with the same exponent vector is the product of m_d factorials, where m_d is the number of shores of size d. The count follows by identifying each fiber with the permutations preserving the shore sizes."))),
                DescribeRole.Theorem))));
}
