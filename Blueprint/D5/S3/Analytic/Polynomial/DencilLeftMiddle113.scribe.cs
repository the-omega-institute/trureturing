using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Polynomial;

internal sealed class DencilLeftMiddle113Document : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Dencil's quantitative endpoint comparison through x = 3/4.",
        H("Dencil's left and middle interval comparison"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("dencil-left-middle-odd-degree-ge-113"),
                DeclarationHandle.Create("D5/S3/Analytic/Polynomial/DencilLeftMiddle113."
                    + "endpoint_minimum_left_middle_of_odd_degree_ge_113"),
                H("Quantitative comparison from degree 113"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "For every odd n ≥ 113, 1 < α < 2, and −1 ≤ x ≤ 3/4, the gap "
                    + "Q(α,n)(x) − Q(α,n)(−1) is at least "
                    + "(1222/1567875) normalizer(α,n)² (α−1)(2−α)(x+1). "
                    + "This bound is positive for x > −1, and the gap vanishes at x = −1. "
                    + "The Lean statement uses t = α−1 and odd k = n−2 ≥ 111. "
                    + "Odd degrees 3 through 111 fall outside this theorem."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "Put t = α−1, k = n−2, and x = −cos u for 1 < α < 2. With "
                + "v = (1−s)/(1+s) and y = (x+1)(1−v²)/2, the kernel secant "
                + "dominates its left-end derivative times 1 + (3/2)y + 2y². "
                + "After multiplication by (1−y)² the remaining term is "
                + "y³(5−4y)/2. The reflected density bounds the constant term below "
                + "by 19/240. The piecewise polynomial density integrates against "
                + "(1−v²) and (1−v²)² to 19687973/637875000 and "
                + "16420123591/861131250000, respectively. For −3/4 ≤ x ≤ −1/2, "
                + "these contributions give a limiting secant of at least "
                + "(171/2000)(1−t).")),
            Paragraph(Text(
                "The absolute smooth error on this same interval is at most "
                + "(73/50)(1−t)/k. At the endpoint, keeping the factors t(1−t) "
                + "and t(1−t)/k in the differentiated radial products bounds the "
                + "error by (87/100)(1−t)/k. Since x+1 ≥ 1/4, the absolute "
                + "difference of the two errors divided by x+1 is at most "
                + "(233/25)(1−t)/k. After accounting for the beta normalizer, "
                + "the remaining secant coefficient is at least "
                + "(112/113)(171/2000) − (233/25)/111 = 1222/1567875. "
                + "This is the minimum of the four smooth error budgets at n = 113.")),
            Paragraph(Text(
                "The endpoint cross coefficient exceeds 7/32. On the first short arc "
                + "0 < u ≤ 2/(n+t), the sine expansion gives a normalized gain of at least "
                + "u²[(29/1000)n²−(13/4)n−5/n³]. On the second short arc "
                + "2/(n+t) ≤ u ≤ 73/100, the phase (n+t)u is at least 2. Up to π, "
                + "the sine is bounded by sin 2 ≤ 14/15. "
                + "Beyond π the denominator gives the required phase bound. The resulting "
                + "gain is at least 91/800−12/n−(5/2)/n³. Both bounds are positive "
                + "for n ≥ 113. The middle-arc gain exceeds 1/10 for 0 < u < π "
                + "with |cos u| ≤ 3/4.")),
            Paragraph(Text(
                "The smooth gain after subtracting its removable endpoint value is "
                + "at least (1222/1567875)(1−t)(x+1). The two short-arc bounds and the middle-arc "
                + "bound give a nonnegative oscillatory gain. Restoring the scale "
                + "multiplies the smooth gain by normalizer(1+t,k+2)² t.")))));
}
