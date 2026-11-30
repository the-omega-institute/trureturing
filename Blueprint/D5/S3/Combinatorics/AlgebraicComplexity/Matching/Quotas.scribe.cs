using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Matching;

internal sealed class QuotasDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "One selected triple in every coordinate fiber", H("One selected triple in every coordinate fiber"),
        Blocks(
            Paragraph(Text("Counting each coordinate fiber yields a description of perfect tripartite matchings by Boolean constraints on triples.")),
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Matching/Quotas.quotas_iff"),
                H("quotas_iff"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("The three cardinality-one conditions are exactly the three unique-choice conditions.")))),
            Describe.Lean(DescribeId.Create("result-2"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Matching/Quotas.quota_eq_mask"),
                H("quota_eq_mask"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("Reindex the sum over selectors using equivalence of the two validity predicates.")))),
            Describe.Lean(DescribeId.Create("result-3"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Matching/Quotas.quota_lower_bound"),
                H("quota_lower_bound"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("For sufficiently large orders the quota polynomial obeys the same gate lower bound as the rational permanent.")))))));
}
