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
                H("Odd degrees at least 155"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "For every odd integer n ≥ 155, 1 < α ≤ 2 and −1 ≤ x ≤ 1, "
                    + "Dencil's sign polynomial satisfies Q(α,n)(x) ≥ Q(α,n)(−1). "
                    + "This is the large-degree range of Conjecture 24.1 in arXiv:2612.04540v1."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "For x ≥ 3/4, the right-interval comparison applies up to x = 1. "
                + "For x < 3/4 and 1 < α < 2, set t = α−1 and k = n−2. "
                + "Then 0 < t < 1 and k is odd with k ≥ 153, so the left and middle interval "
                + "comparison applies to the same polynomial. At α = 2 the polynomial is constant, "
                + "and at x = −1 the comparison is equality.")),
            Paragraph(Text(
                "On −3/4 ≤ x ≤ −1/2, the limiting secant is at least "
                + "(218144693/3402000000)(1−t) by the first two moments of the lower density. "
                + "Splitting the smooth error estimate at x = −5/8 gives a uniform bound "
                + "of (37/25)(1−t)/k on this interval. Adding the endpoint error "
                + "and dividing by x+1 ≥ 1/4 gives a secant error of at most (9.68/k)(1−t). "
                + "With the normalizer at least 154/155, this leaves room for the "
                + "positive secant margin (1−t)/5000 at k = 153.")))));
}
