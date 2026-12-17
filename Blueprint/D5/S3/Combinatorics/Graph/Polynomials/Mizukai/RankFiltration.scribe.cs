using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Polynomials.Mizukai;

internal sealed class RankFiltrationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Polynomials/Mizukai/RankFiltration.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphMetrics/mizukai2026negami");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rank subquotients of the square-zero edge algebra and multiplication of their classes.",
        H("The rank filtration of the square-zero edge quotient"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("mizukai-rank-grade"),
                DeclarationHandle.Create(Owner + "rankGradeBasis"),
                H("The exact-rank monomial coordinates"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "The polynomial quotient has squarefree edge monomials as a basis. "
                    + "The rank-d quotient divides the subspace supported in ranks at most d "
                    + "by the subspace supported in ranks below d. Its coordinates are indexed "
                    + "by the subsets of rank d, as in Definition 9.1 of arXiv v2."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mizukai-rank-grade-multiplication"),
                DeclarationHandle.Create(Owner + "rankGradeToQuotient_mul_monomial"),
                H("Multiplication in the rank subquotients"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Rank subadditivity gives multiplication at the sum of the rank bounds. "
                    + "A lower-rank representative in either input gives a lower-rank product, "
                    + "so multiplication descends to the subquotients. As in Lemma 9.2, a "
                    + "monomial class product survives exactly for disjoint subsets whose "
                    + "union has rank equal to the sum of the bounds."))),
                DescribeRole.Theorem)), []));
}
