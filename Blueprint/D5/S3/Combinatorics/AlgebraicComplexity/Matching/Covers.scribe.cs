using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Matching;

internal sealed class CoversDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact covers as pairs of permutations", H("Exact covers as pairs of permutations"),
        Blocks(
            Paragraph(Text("Each row chooses its two other coordinates. Requiring a unique preimage for each coordinate produces two permutations.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Matching/Covers.cover_eq_matching"),
                H("cover_eq_matching"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("Transport the polynomial sum along the bijection between covers and pairs of permutations.")))),
            Describe.Lean(DescribeId.Create("result-2"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Matching/Covers.cover_lower_bound"),
                H("cover_lower_bound"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("The monomial sums agree at each matrix order, so their exact circuit bounds agree.")))))));
}
