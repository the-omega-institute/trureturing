using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutations;

internal sealed class WeightedPermutationFailureDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Permutations/WeightedPermutationFailure.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Bounds on strict winner failures in weighted permutation assignments.",
        H("Weighted permutation failure bounds"),
        Blocks(
            Describe.Lean(DescribeId.Create("weighted-permutation-score"),
                DeclarationHandle.Create(Owner + "score"), H("Weighted column score"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A permutation assigns one label to each row of a finite carrier. Each column score adds its fixed offset to the sum of its entries at the assigned labels, weighted by their rows. A row wins if its assigned label strictly beats every other label."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("weighted-contrast-failures"),
                DeclarationHandle.Create(Owner + "contrastFailures"), H("Failed designated comparisons"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A permutation contributes when the distinguished row receives a label in the marked set and its score is at most the score of that label's designated competitor. The competitor assignment is itself a permutation of the marked labels."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("weighted-contrast-failure-bound"),
                DeclarationHandle.Create(Owner + "contrast_failure_bound"), H("Balanced relabelling bound"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let n be the carrier size and r the marked-set size, with r at least two. For each (r−1)-subset of the other rows, multiply the distinguished row's weight times r−1 minus the subset's total weight by the summed marked diagonal contrast. If each product is nonpositive, then r−1 times the failed comparison count is at least (n−1) factorial. In particular, a maximum distinguished weight suffices when the summed marked diagonal contrast is nonpositive. Here the diagonal contrast sums the marked diagonal entries minus their designated competitor entries. When the competitor permutation has no fixed points, each counted comparison is a failure to win, including a tie.")),
                    Paragraph(Text("Fix a pivot label for the distinguished row. Hold the unmarked assignments fixed and, for each marked target label, rotate the remaining marked labels through all positions. Adding the rotated contrasts over the targets cancels the offsets, the unmarked contributions, and the sum of marked column terms. The remaining diagonal contrast is multiplied by the weight excess for the selected rows. Each pivot assignment therefore yields a failed comparison. The failed assignment determines its target, and the rotation index lets us reconstruct the pivot assignment, giving the count."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("weighted-swap-success"),
                DeclarationHandle.Create(Owner + "swap_success"), H("Comparison on a two-row exchange"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Use two distinct query rows, with independently chosen offsets and a shared score table. For each row, the weights are a nondecreasing function of the inner product of that row's vector with the other row vectors. If both rows win on both assignments of an exchange pair, each self-weight exceeds its cross-weight. The sum of the two diagonal entries for the exchanged labels also strictly exceeds the sum of their off-diagonal entries.")),
                    Paragraph(Text("For either query, adding its two strict score contrasts cancels the offsets and untouched rows. The result is the weight difference times the same alternating table contrast. Both weight differences cannot be negative, by nonnegativity of the squared distance between the two query vectors."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("weighted-pool-failures"),
                DeclarationHandle.Create(Owner + "pool_failure_bound"), H("Failure count in a restricted pool"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For two distinct query rows with nondecreasing weight maps, if the first row's self-weight is at most its cross-weight, each unordered exchange pair wholly present in any pool forces at least one failure among the two queries at its two assignments. Each assignment belongs to at most one exchange pair, so counting these failures with their query row gives at least the number of pairs."))),
                DescribeRole.Theorem)),
        []));
}
