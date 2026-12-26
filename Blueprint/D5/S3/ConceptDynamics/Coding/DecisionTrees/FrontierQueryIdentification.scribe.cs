using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.Coding.DecisionTrees;

internal sealed class FrontierQueryIdentificationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/ConceptDynamics/Coding/DecisionTrees/FrontierQueryIdentification.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact fixed and adaptive identification with first-disagreement queries.",
        H("Recovering finite words from first-disagreement queries"),
        Blocks(
            Describe.Lean(DescribeId.Create("frontier-query-depth"),
                DeclarationHandle.Create(Owner + "depth"), H("Depth-only response"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("A query is a full focus word. The response is the index of the first difference, or a separate response for an exact match. The full response additionally gives the hidden symbol at that index."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("frontier-query-prefix-stability"),
                DeclarationHandle.Create(Owner + "projection_peripheral_agreement_iff"), H("Stability of a first-disagreement response"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("If a word first disagrees with a focus at position d, another word gives the same full response exactly when the two words agree through d inclusive. The indices after d are unrestricted."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("frontier-query-full-fixed"),
                DeclarationHandle.Create(Owner + "full_fixed_iff"), H("Whole-word recovery with full responses"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For positive length K and at least two alphabet symbols, a fixed family identifies every hidden word exactly when it contains a focus extending every length-(K−1) prefix.")),
                    Paragraph(Text("If a prefix is missing, two distinct words extending it give the same response at every focus. If the prefix is covered, the corresponding focus gives either a match or the last symbol, and its response also fixes the prefix."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("frontier-query-depth-fixed"),
                DeclarationHandle.Create(Owner + "depth_fixed_iff"), H("Whole-word recovery with depths alone"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For positive length, a fixed family identifies every word from depths alone exactly when it omits at most one word per length-(K−1) prefix. A queried word is identified by its match response. Two missing words with the same prefix are indistinguishable. With different prefixes, a focus extending one prefix separates them. The criterion includes single-symbol alphabets."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("frontier-query-full-fixed-budget"),
                DeclarationHandle.Create(Owner + "fixed_full_budget"), H("Minimum fixed full-response budget"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("With q+1 symbols and q>0, the minimum fixed budget for K≥1 is (q+1)^(K−1). One focus per length-(K−1) prefix attains the bound. The budget is zero when the word is empty or the alphabet has one symbol."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("frontier-query-depth-fixed-budget"),
                DeclarationHandle.Create(Owner + "fixed_depth_budget"), H("Minimum fixed depth-only budget"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("With q+1 symbols and K≥1, the minimum fixed depth-only budget is q(q+1)^(K−1). Omit one word from each prefix class. The budget is zero when the word is empty or the alphabet has one symbol."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("frontier-query-depth-adaptive-budget"),
                DeclarationHandle.Create(Owner + "depth_adaptive_budget"), H("Minimum adaptive depth-only budget"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("With q+1 symbols and length K, deterministic adaptive identification from depth-only responses has worst-case budget exactly qK, measured on the transcripts actually produced by hidden words.")),
                    Paragraph(Text("After each response the candidate words form a product of allowed-symbol sets. The total of their sizes minus one per coordinate starts at qK. A query chosen from the product either identifies the word or deletes at least one candidate symbol. For the lower bound, answer at the first coordinate that can disagree. That response keeps all earlier candidates and removes at most one symbol, so a nontrivial product remains until the required number of queries."))),
                DescribeRole.Theorem))));
}
