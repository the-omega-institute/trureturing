using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Polynomial;

internal sealed class DencilLeftMiddle77Document : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Dencil's quantitative endpoint comparison through x = 3/4.",
        H("Dencil's left and middle interval comparison from degree 61"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("dencil-left-middle-odd-degree-ge-61"),
                DeclarationHandle.Create("D5/S3/Analytic/Polynomial/DencilLeftMiddle77."
                    + "endpoint_minimum_left_middle_from_61"),
                H("Quantitative comparison through x = 3/4"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "For odd n ≥ 61, 1 < α < 2, and −1 ≤ x ≤ 3/4, the endpoint gap is at least "
                    + "normalizer(α,n)² (α−1)(2−α)(x+1)/10000. The gap is positive for x > −1. "
                    + "The Lean statement uses t = α−1 and odd k = n−2 ≥ 59."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("dencil-left-middle-odd-degree-ge-67"),
                DeclarationHandle.Create("D5/S3/Analytic/Polynomial/DencilLeftMiddle77."
                    + "endpoint_minimum_left_middle_from_67"),
                H("Quantitative comparison through x = 3/4"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "For odd n ≥ 67, 1 < α < 2, and −1 ≤ x ≤ 3/4, the endpoint gap is at least "
                    + "normalizer(α,n)² (α−1)(2−α)(x+1)/10000. The gap is positive for x > −1. "
                    + "The Lean statement uses t = α−1 and odd k = n−2 ≥ 65."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("dencil-left-middle-odd-degree-ge-77"),
                DeclarationHandle.Create("D5/S3/Analytic/Polynomial/DencilLeftMiddle77."
                    + "endpoint_minimum_left_middle_of_odd_degree_ge_77"),
                H("Quantitative comparison through x = 3/4"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "For odd n ≥ 77, 1 < α < 2, and −1 ≤ x ≤ 3/4, the endpoint gap is at least "
                    + "normalizer(α,n)² (α−1)(2−α)(x+1)/10000. The gap is positive for x > −1. "
                    + "The Lean statement uses t = α−1 and odd k = n−2 ≥ 75."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "Put t = α−1, k = n−2 and x = −cos u. On the unit disk the two radial moduli "
                + "are reciprocal. Splitting the larger modulus at 8/5 and 23/10 bounds the "
                + "smooth error by 1.74(1−t)/k for t ≤ 17/20 and by 2.064(1−t)/k "
                + "for all 0 < t < 1. The numerator estimate retains the factors t and t². "
                + "For t ≥ 17/20, the reflected density strengthens the constant term of the "
                + "limiting secant from 2/25 to 179/2000. The even Schwarz estimate and "
                + "real-arc estimates then give the margin on five subintervals.")),
            Paragraph(Text(
                "Put m = n+t. The real endpoint cross coefficient exceeds 207/1000. "
                + "On 0 < mu ≤ 2 the quadratic oscillatory lower bound is "
                + "u²((11/400)n² − (8/5)n − 5/n³). Cauchy circles of radius 3/4 "
                + "give the first and second cross-quotient derivative bounds 8 and 22. "
                + "For 2 ≤ mu ≤ 4, the local cross-quotient estimate preserves the gain. "
                + "For mu ≥ 4, the sine ratio is at most 11m/40 on the short arc. "
                + "Both secondary short arcs have gain at least 1/200, and the middle "
                + "arc has gain greater than 6/100. The endpoint margin follows for k ≥ 59.")))));
}
