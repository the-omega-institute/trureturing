using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Matching;

internal sealed class MasksDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Boolean masks for covers", H("Boolean masks for covers"),
        Blocks(
            Paragraph(Text("A Boolean mask records every selected triple in a cover. Choosing the unique entry of each row recovers the cover and its monomial.")),
            Describe.Lean(DescribeId.Create("mask-eq-cover-over"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Matching/Masks.mask_eq_cover_over"),
                H("mask_eq_cover_over"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Algebra/anthropic2026vp")),
                Blocks(Paragraph(Text("In each row, the product of Boolean-selected factors is the unique selected variable over any commutative semiring.")))),
            Describe.Lean(DescribeId.Create("mask-lower-bound-over"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Matching/Masks.mask_lower_bound_over"),
                H("mask_lower_bound_over"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Algebra/anthropic2026vp")),
                Blocks(Paragraph(Text("Reindexing the cover sum gives the mask inequality over every field outside characteristic two, with the same threshold and coefficient.")))),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Matching/Masks.mask_eq_cover"),
                H("mask_eq_cover"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Algebra/anthropic2026vp")),
                Blocks(Paragraph(Text("Reindex the polynomial sum along the equivalence between valid masks and covers.")))),
            Describe.Lean(DescribeId.Create("result-2"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Matching/Masks.mask_lower_bound"),
                H("mask_lower_bound"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Algebra/anthropic2026vp")),
                Blocks(Paragraph(Text("The equality of formal polynomials transfers the quantitative matching bound to valid masks.")))))));
}
