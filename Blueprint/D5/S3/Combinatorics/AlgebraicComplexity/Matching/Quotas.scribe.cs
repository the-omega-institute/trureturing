using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Matching;

internal sealed class QuotasDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "One selected triple in every coordinate fiber", H("One selected triple in every coordinate fiber"),
        Blocks(
            Paragraph(Text("Count the selected triples in each coordinate fiber. Cardinality one in every fiber characterizes the Boolean masks for tripartite matchings.")),
            Describe.Lean(DescribeId.Create("quota-eq-mask-over"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Matching/Quotas.quota_eq_mask_over"),
                H("quota_eq_mask_over"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Algebra/anthropic2026vp")),
                Blocks(Paragraph(Text("The equality uses only reindexing of the finite sum and holds over every commutative semiring.")))),
            Describe.Lean(DescribeId.Create("quota-lower-bound-over"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Matching/Quotas.quota_lower_bound_over"),
                H("quota_lower_bound_over"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Algebra/anthropic2026vp")),
                Blocks(Paragraph(Text("For every zero or prime characteristic other than two, a single threshold works for every field of that characteristic. A circuit for the quota polynomial then has more than m^(log₂(m)^(1/3)/1600²) gates.")))),
            Describe.Lean(DescribeId.Create("permanent-matching-quota-bounds"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Matching/Quotas.permanent_matching_quota_bounds"),
                H("permanent_matching_quota_bounds"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Algebra/anthropic2026vp")),
                Blocks(Paragraph(Text("A single characteristic-dependent threshold bounds the gate count for the permanent and all four matching-polynomial descriptions simultaneously.")))),
            Describe.Lean(DescribeId.Create("quota-lower-bound-fixed"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Matching/Quotas.quota_lower_bound_fixed"),
                H("quota_lower_bound_fixed"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Algebra/anthropic2026vp")),
                Blocks(Paragraph(Text("The rational quota polynomial satisfies the strict gate bound at coefficient 1/1600².")))),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Matching/Quotas.quotas_iff"),
                H("quotas_iff"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Algebra/anthropic2026vp")),
                Blocks(Paragraph(Text("The three cardinality-one conditions are exactly the three unique-choice conditions.")))),
            Describe.Lean(DescribeId.Create("result-2"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Matching/Quotas.quota_eq_mask"),
                H("quota_eq_mask"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Algebra/anthropic2026vp")),
                Blocks(Paragraph(Text("Reindex the sum over selectors using equivalence of the two validity predicates.")))),
            Describe.Lean(DescribeId.Create("result-3"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Matching/Quotas.quota_lower_bound"),
                H("quota_lower_bound"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Algebra/anthropic2026vp")),
                Blocks(Paragraph(Text("For sufficiently large orders the quota polynomial obeys the same gate lower bound as the rational permanent.")))))));
}
