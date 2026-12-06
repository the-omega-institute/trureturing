using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Polynomial;

internal sealed class DencilLargeOddDegreeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Dencil's endpoint inequality on the full interval at large odd degree.",
        H("Dencil's endpoint minimum at large odd degree"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("dencil-endpoint-minimum-of-large-odd-degree"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/Polynomial/DencilLargeOddDegree.endpoint_minimum_of_large_odd_degree"),
                H("Odd degrees at least 131"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "For every odd integer n ≥ 131, 1 < α ≤ 2 and −1 ≤ x ≤ 1, "
                    + "Dencil's sign polynomial satisfies Q(α,n)(x) ≥ Q(α,n)(−1). "
                    + "This is the large-degree range of Conjecture 24.1 in arXiv:2612.04540v1."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "For x ≥ 3/4, the right-interval comparison applies up to x = 1. "
                + "For x < 3/4 and 1 < α < 2, set t = α−1 and k = n−2. "
                + "Then 0 < t < 1 and k is odd with k ≥ 129, so the left and middle interval "
                + "comparison applies to the same polynomial. At α = 2 the polynomial is constant, "
                + "and at x = −1 the comparison is equality.")),
            Paragraph(Text(
                "The reflected-density estimate gives a uniform limiting secant of "
                + "at least (19/240)(1−t). On the short arc the endpoint-subtracted smooth "
                + "error is at most (41/5)(1−t)(x+1)/k. On the adjacent interval "
                + "−3/4 ≤ x ≤ −1/2, the bound is (242/100)(1−t)/k before dividing "
                + "by x+1 ≥ 1/4. With the normalizer at least 130/131, all smooth "
                + "estimates leave a positive secant margin of (1−t)/5000 at k = 129.")),
            Paragraph(Text(
                "The oscillatory comparison uses u = arccos(−x) and m = n+t. "
                + "On the arc mu ≤ 2 the quadratic gain is bounded below by "
                + "u²[(26/1000)n²−(13/4)n−5/n³]. On the rest of the short arc "
                + "the lower bound is 49/500−12/n−(5/2)/n³. Both are positive at "
                + "n ≥ 131, and the middle arc gives a gain greater than 1/10.")))));
}
