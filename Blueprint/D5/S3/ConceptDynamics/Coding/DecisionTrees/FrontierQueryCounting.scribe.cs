using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.Coding.DecisionTrees;

internal sealed class FrontierQueryCountingDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/ConceptDynamics/Coding/DecisionTrees/FrontierQueryCounting.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sharp reachable-transcript and fixed-response counts for full first-disagreement answers.",
        H("Counting first-disagreement responses"),
        Blocks(
            Describe.Lean(DescribeId.Create("frontier-query-capacity"),
                DeclarationHandle.Create(Owner + "capacity"), H("Adaptive capacity"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The capacity M(n,b) for q+1 symbols is the sum of binomial(n,i) q^i over i from 0 to b."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("frontier-query-capacity-recurrence"),
                DeclarationHandle.Create(Owner + "capacity_recurrence"), H("Initial values and Pascal recurrence"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Zero length and zero budget each give one transcript. The recurrence is M(n+1,b+1) = M(n,b+1) + q M(n,b)."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("frontier-query-optimal-adaptive"),
                DeclarationHandle.Create(Owner + "full_adaptive_optimum"), H("Sharp adaptive transcript count"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Among deterministic protocols whose actual transcript length is at most b for every hidden word, the maximum number of distinct transcripts for length n is M(n,b). Each transcript includes the queries and their actual dependent responses.")),
                    Paragraph(Text("On a fixed-prefix candidate set, a query contradicting that prefix gives a constant answer. A query extending the prefix splits off an exact match and, at each remaining position, q cylinders for the possible different symbols. Those branches use one fewer query. Replacing the guessed symbol by the reported one yields a continuation in its cylinder and attains each bound."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("frontier-query-full-adaptive-budget"),
                DeclarationHandle.Create(Owner + "full_adaptive_recovery"), H("Minimum adaptive full-response budget"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For at least two symbols the sharp budget to identify the entire length-n word is n. At that depth all words can yield distinct transcripts, and below it the capacity is strictly less than the number of words. One-symbol alphabets and empty words require zero queries."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("frontier-query-fixed-image"),
                DeclarationHandle.Create(Owner + "joint_count"), H("Exact joint image for a fixed family"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For each depth d below the length, count the distinct length-d prefixes extended by the family. The number of distinct joint responses is one plus q times the sum of these prefix counts. The formula includes the empty family, whose response is constant.")),
                    Paragraph(Text("For a nonempty family, split the hidden words by their first symbol. The queries starting with that symbol give the remaining response family, while the others report an immediate disagreement. The joint images for two different first symbols are disjoint. Induction adds exactly q per covered prefix."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("frontier-query-optimal-fixed"),
                DeclarationHandle.Create(Owner + "full_fixed_optimum"), H("Sharp joint image under a fixed budget"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("At most b fixed queries give at most one plus q times the sum, over depths d below n, of min(b,(q+1)^d). This is attained simultaneously at every depth by taking the first min(b,(q+1)^n) words in radix order with the first symbol as the least significant digit. Their prefixes are the residues modulo (q+1)^d."))),
                DescribeRole.Theorem))));
}
