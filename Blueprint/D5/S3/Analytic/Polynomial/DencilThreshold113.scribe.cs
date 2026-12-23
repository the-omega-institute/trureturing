using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Polynomial;

internal sealed class DencilThreshold113Document : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Dencil's full-interval endpoint comparison for odd degrees at least 113.",
        H("Dencil's endpoint minimum from degree 113"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("dencil-endpoint-minimum-of-odd-degree-ge-113"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/Polynomial/DencilThreshold113.endpoint_minimum_of_odd_degree_ge_113"),
                H("Odd degrees at least 113"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "For every odd n ≥ 113, 1 < α ≤ 2, and −1 ≤ x ≤ 1, the gap "
                    + "Q(α,n)(x) − Q(α,n)(−1) for Dencil's sign polynomial is at least "
                    + "(1222/1567875) normalizer(α,n)² (α−1)(2−α)(x+1). The gap is "
                    + "nonnegative and vanishes exactly when α = 2 or x = −1. This proves the endpoint "
                    + "inequality in Conjecture 24.1 of arXiv:2612.04540v1 for odd n ≥ 113. "
                    + "Odd degrees 3 through 111 fall outside this theorem."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "The comparison through x = 3/4 follows from the quadratic correction "
                + "to the limiting secant, the smooth error bounds, and the oscillatory "
                + "gain on the short and middle arcs.")),
            Paragraph(Text(
                "For 1 < α < 2, the left and middle estimates give the stated margin on "
                + "−1 ≤ x ≤ 3/4. On 3/4 ≤ x ≤ 1, the Abel comparison bounds the gap below "
                + "by one hundredth of the second lag weight. For n ≥ 11 that lag bound "
                + "dominates the proportional margin with any coefficient up to 81/40000. "
                + "The margin is positive for −1 < x ≤ 1. "
                + "At α = 2 the polynomial is constant, and at x = −1 the gap is zero.")))));
}
