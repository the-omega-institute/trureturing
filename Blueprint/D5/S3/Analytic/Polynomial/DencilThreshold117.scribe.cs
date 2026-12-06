using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Polynomial;

internal sealed class DencilThreshold117Document : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Dencil's full-interval endpoint comparison for odd degrees at least 117.",
        H("Dencil's endpoint minimum from degree 117"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("dencil-endpoint-minimum-of-odd-degree-ge-117"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/Polynomial/DencilThreshold117.endpoint_minimum_of_odd_degree_ge_117"),
                H("Odd degrees at least 117"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "For every odd n ≥ 117, 1 < α ≤ 2, and −1 ≤ x ≤ 1, the gap "
                    + "Q(α,n)(x) − Q(α,n)(−1) for Dencil's sign polynomial is nonnegative "
                    + "and vanishes exactly when α = 2 or x = −1. This proves the endpoint "
                    + "inequality in Conjecture 24.1 of arXiv:2612.04540v1 for odd n ≥ 117. "
                    + "Odd degrees below 117 fall outside the theorem and are treated separately."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "For the analytic estimates put t = α−1 with 0 < t < 1, k = n−2, "
                + "and x = −cos u. For 0 < s < 1 and −1 < x < 1, the two-term lower "
                + "bound for the kernel secant is its derivative at x = −1 multiplied by "
                + "1 + 3s(x+1)/(1+s)² = 1 + (3/4)(x+1)(1−v²), where v = (1−s)/(1+s). "
                + "Integrating against the positive weight gives a lower bound for the limiting "
                + "secant. The reflected "
                + "density supplies the constant term 19/240, and the piecewise polynomial "
                + "lower density supplies the correction through its (1−v²) moment "
                + "19687973/637875000. On −3/4 ≤ x ≤ −1/2 the resulting secant is at least "
                + "(1699/20000)(1−t). On this same interval, splitting at cos u = 7/10 "
                + "bounds the absolute smooth error by (73/50)(1−t)/k. The absolute "
                + "difference from the endpoint error, divided by x+1, is at most "
                + "(48/5)(1−t)/k.")),
            Paragraph(Text(
                "The endpoint cross coefficient exceeds 7/32. On the first short arc "
                + "0 < u ≤ 2/(n+t), the sine expansion gives a normalized gain of at least "
                + "u²[(29/1000)n²−(13/4)n−5/n³]. On the second short arc "
                + "2/(n+t) ≤ u ≤ 73/100, the phase (n+t)u is at least 2. Up to π, "
                + "the sine is bounded by sin 2 ≤ 14/15. "
                + "Beyond π the denominator gives the required phase bound. The resulting "
                + "gain is at least 91/800−12/n−(5/2)/n³. Both bounds are positive "
                + "for n ≥ 117. The middle-arc gain exceeds 1/10 for 0 < u < π "
                + "with |cos u| ≤ 3/4.")),
            Paragraph(Text(
                "For 1 < α < 2, the left and middle estimates bound the gap below by "
                + "normalizer(1+t,k+2)² t(1−t)(x+1)/5000 on −1 ≤ x ≤ 3/4. "
                + "This is positive for x > −1. On 3/4 ≤ x ≤ 1, the right-interval comparison bounds "
                + "the gap below by one hundredth of the second lag weight. That weight "
                + "is positive for 1 < α < 2, so strictness holds through x = 1. "
                + "At α = 2 the polynomial is constant, and at x = −1 the gap is zero.")))));
}
