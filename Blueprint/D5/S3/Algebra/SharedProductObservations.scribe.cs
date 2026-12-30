using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra;

internal sealed class SharedProductObservationsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Algebra/SharedProductObservations.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Shared evaluated subtrees do not contribute their internal errors to the comparison of two product observations.",
        H("Shared subtrees in perturbed group products"),
        Blocks(
            Describe.Lean(DescribeId.Create("shared-evaluated-prefix-append"),
                DeclarationHandle.Create(Owner + "append_bound"),
                H("Error bound for appending a word"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("In a monoid with a bi-invariant pseudometric, a trace records exact inputs, observed values and local nonnegative radii. A radius at an internal node compares its observed value with the product of its two observed child values. A radius at a leaf compares the input with the observed leaf value.")),
                    Paragraph(Text("Replace shared evaluated subtrees by leaves with their observed values and radius zero. The two upper trees use the same ordered list of shared values, with the second appending the observed value of a noisy suffix evaluation. The distance from the first observed endpoint multiplied by the exact suffix product to the second observed endpoint is bounded by the sum of both upper budgets and the suffix budget. No bound inside a sealed subtree is needed."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("shared-prefix-tail-comparison"),
                DeclarationHandle.Create(Owner + "compare_tails"),
                H("Comparison after changing one tail"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("In a group, for two evaluations with equal leaf counts and aligned splits outside the shared prefix blocks, seal each maximal subtree lying wholly in the shared prefix. Its observed value must agree between the two evaluations. The shortened input words have the same prefix of sealed values and retain their respective exact suffix inputs.")),
                    Paragraph(Text("Multiply the first endpoint on the right by the inverse of the first exact suffix product and then by the second exact suffix product. The distance to the second endpoint is bounded by the sum of the shortened tree budgets. The result includes an empty prefix or an empty tail."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("signed-shared-product-recovery"),
                DeclarationHandle.Create(Owner + "recover"),
                H("Signed endpoint and candidate word recovery"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Identify endpoints in a monoid modulo a central involution. Compare two valid extensions with the same signed start and the same endpoint class. Each extension has its own shared blocks and its own error budget.")),
                    Paragraph(Text("A strict gap between the first exact word product and the second multiplied by the involution, exceeding the sum of the two budgets, forces equality of the signed endpoints. To force equality of candidate labels, require that for different labels both signed distances between the products exceed that sum. Word recovery uses this different-label condition even when a same-word opposite-sign gap is unavailable."))),
                DescribeRole.Theorem)),
        []));
}
