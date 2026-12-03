using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Matching;

internal sealed class CoversDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact covers as pairs of permutations", H("Exact covers as pairs of permutations"),
        Blocks(
            Paragraph(Text("For each row, record the second and third coordinates of the selected triple. Covering each second and third coordinate exactly once yields a pair of permutations.")),
            Describe.Lean(DescribeId.Create("cover-eq-matching-over"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Matching/Covers.cover_eq_matching_over"),
                H("cover_eq_matching_over"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Algebra/anthropic2026vp")),
                Blocks(Paragraph(Text("The bijection preserves every monomial with coefficient one in every commutative semiring.")))),
            Describe.Lean(DescribeId.Create("cover-lower-bound-over"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Matching/Covers.cover_lower_bound_over"),
                H("cover_lower_bound_over"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Algebra/anthropic2026vp")),
                Blocks(Paragraph(Text("Matching and cover polynomials are equal over the field, so the characteristic-dependent threshold and exponent coefficient 1/1600² apply to the cover polynomial.")))))));
}
