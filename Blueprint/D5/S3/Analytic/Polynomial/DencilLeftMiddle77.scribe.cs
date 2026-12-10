using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Polynomial;

internal sealed class DencilLeftMiddle77Document : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Dencil's quantitative endpoint comparison through x = 3/4.",
        H("Dencil's left and middle interval comparison from degree 67"),
        Blocks(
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
                "Put t = α−1, k = n−2 and x = −cos u. On the unit disk the moduli "
                + "of the two radial arguments are reciprocal. Splitting the larger modulus "
                + "at 8/5 and 23/10 yields the smooth-error bound 2.064(1−t)/k. "
                + "An even Schwarz estimate on the intervals u ≤ 0.81 and u ≤ 0.9 "
                + "then combines with the linear and quadratic corrections to the limiting secant.")),
            Paragraph(Text(
                "Put m = n+t. On 0 < mu ≤ 2 the quadratic oscillatory lower bound "
                + "has coefficients 279/10000 and 7/4. For 2 ≤ mu ≤ 3, Cauchy's "
                + "derivative estimate bounds the change from the cross quotient at zero. "
                + "For mu ≥ 3 the sine ratio is at most 11m/30 on the short arc. "
                + "Both secondary short arcs have gain at least 1/200, and the middle "
                + "arc has gain greater than 7/100. The endpoint margin follows for k ≥ 65.")))));
}
