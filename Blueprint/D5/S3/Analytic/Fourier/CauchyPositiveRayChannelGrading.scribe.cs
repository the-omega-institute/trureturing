using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class CauchyPositiveRayChannelGradingDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/Fourier/CauchyPositiveRayChannelGrading.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Weighted aperture degrees of distinct positive-ray Cauchy channels.",
        H("Positive-ray Cauchy channel assignments"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weighted-assignment-bound"),
                DeclarationHandle.Create(Module + "weighted_assignment_bound"),
                H("The weighted bound for arbitrary offsets"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The channel labels L, U and O distinguish the two right endpoints "
                        + "and the left sliver. At denominator level m and polynomial degree h, "
                        + "the right endpoint labels have base 2m + 4h and slope 2m + 1. "
                        + "The left sliver label has base 2m + 2h and slope 2m + 2. "
                        + "The assignment cost adds each selected base once and adds each "
                        + "product of an offset with the slope assigned to it on either side.")),
                    Paragraph(Text(
                        "Fix an injective selection of n channels, strictly increasing natural "
                        + "offset lists R and C, and a permutation σ that puts the slopes in weakly "
                        + "decreasing order. Let p count slopes at least three, s count slopes "
                        + "equal to two, and d = n − p − s. The initial cost with σ on both sides "
                        + "is at least B(n,p,s) from equation (13). Replacing initial offsets by "
                        + "R and C adds at least the sum of their offsets above the initial "
                        + "positions. For R and C, the cost using σ on both sides is at most "
                        + "the cost of any pair of assignments. Equality in that comparison "
                        + "holds exactly when the two assignments each have weakly decreasing "
                        + "slopes.")),
                    Paragraph(Text(
                        "The first p positions have base at least two and slope at least three. "
                        + "In the slope-two block, the polynomial degree is an injective natural "
                        + "code. In the slope-one block, the two right labels of degree h have "
                        + "codes 2h and 2h + 1. Sorting either block's codes gives a list that "
                        + "dominates the initial positions. The bases in the two blocks thus "
                        + "sum to at least s(s − 1) and four times the sum of floor(i/2) "
                        + "over the first d positions, respectively. The slope charges are twice "
                        + "the corresponding sums of position times slope. The rearrangement "
                        + "inequality compares each side with σ and gives the equality condition. "
                        + "https://github.com/the-omega-institute/trureturing-books/issues/10454#issuecomment-7702905589"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exterior-assignment-minima"),
                DeclarationHandle.Create(Module + "exterior_assignment_minima"),
                H("Exact minima from exterior size six to ten"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For n = 6, 7, 8, 9, 10 the minimum of B(n,p,s) over p + s ≤ n "
                        + "is respectively 42, 60, 82, 106, 134. The complete minimizing "
                        + "pairs are (0,2) and (1,1) at size six, (1,2) at sizes seven, "
                        + "eight and nine, and (1,3) and (2,2) at size ten. Every assignment "
                        + "with distinct labels and strictly increasing offsets has cost "
                        + "at least this minimum plus its offset excess.")),
                    Paragraph(Text(
                        "Write r = p + s. The sum of floor(i/2) over the slope-one block "
                        + "is floor((n − r − 1)²/4), including when the block is empty. "
                        + "At fixed r the quadratic in p is minimized over the integers at "
                        + "floor((r − 1)/2) and floor(r/2). The latter is always feasible. "
                        + "After minimizing in p, the forward "
                        + "difference in r is 4r − 2 floor(r/2) − 4 floor((n − r − 1)/2). "
                        + "This difference increases strictly. Its signs on either side of "
                        + "the candidate totals 2, 3, 3, 3, 4 give the unique minimizing "
                        + "total at each size. The integer midpoints give all tied pairs.")),
                    Paragraph(Text(
                        "Each listed pair admits an attaining assignment with initial offsets "
                        + "on both sides. Take the first p labels from L and U at level one "
                        + "and degree zero, then take s left sliver labels at level zero "
                        + "in increasing degree, then take the first d level-zero right "
                        + "labels in increasing degree with L preceding U. The resulting "
                        + "slopes decrease weakly. These minima give the finite aperture "
                        + "grading of equations (12)–(13). The signed coefficient depends "
                        + "on the determinants of the corresponding channel factors. "
                        + "https://github.com/the-omega-institute/trureturing-requests/issues/2090"))),
                DescribeRole.Theorem))));
}
