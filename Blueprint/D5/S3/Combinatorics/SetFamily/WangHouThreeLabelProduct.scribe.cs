using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SetFamily;

internal sealed class WangHouThreeLabelProductDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/wanghou2024crossintersecting");
    private const string Prefix = "D5/S3/Combinatorics/SetFamily/WangHouThreeLabelProduct.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact three-label product and all maximizing pairs for Wang and Hou’s multiset problem.",
        H("Wang–Hou’s exact product for three labels"),
        Blocks(
            Paragraph(Text("Wang and Hou ask for the maximum product of two cross-t-intersecting families of "
                + "k-multisets in Problem 5.4 of The maximal sum of sizes of cross intersecting families for multisets. The theorem "
                + "below determines the product and every optimizer for three labels. Source: "
                + "https://arxiv.org/html/2411.02960v1#S5.Thmthm4 .")),
            Describe.Lean(DescribeId.Create("wang-hou-top-threshold-iff"),
                DeclarationHandle.Create(Prefix + "top_threshold_iff"),
                H("Full intersection forces common singletons"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("For nonempty k-uniform families, cross-k-intersection is equivalent to both families being "
                        + "the same singleton with a member of cardinality k."))
                ), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wang-hou-top-threshold-product"),
                DeclarationHandle.Create(Prefix + "top_threshold_product"),
                H("The product at t = k"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("For k-uniform cross-k-intersecting families, including empty families, the product is at "
                        + "most one. Equality holds exactly for common singletons of a k-multiset."))
                ), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wang-hou-zero-threshold-product"),
                DeclarationHandle.Create(Prefix + "zero_threshold_product"),
                H("The product at t = 0"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("For any two k-uniform families, their product is at most choose(k+2,2)^2. Equality holds "
                        + "exactly for two copies of the whole k-uniform universe."))
                ), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wang-hou-strict-width-product"),
                DeclarationHandle.Create(Prefix + "strict_width_product"),
                H("Strict comparison away from equal critical widths"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("Let t be strictly below k and put d = k-t. Take nonempty k-uniform families with actual "
                        + "width sums W and V. If W+V is at most 6d and the ordered pair (W,V) differs from (3d,3d), "
                        + "their product is strictly below S^2. The width budget alone suffices.")),
                    Paragraph(Text("The quadratic slice size bounds the family size after clipping its centre level to k. "
                        + "Integer polynomial inequalities compare the two clipped quadratics to their common-centre "
                        + "value. For an odd target width below 2k, the nearest unequal widths have an additional "
                        + "penalty because neither width sum is divisible by three. At distance at least two the "
                        + "unpenalized product is already strictly below S^2."))
                ), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wang-hou-three-label-product"),
                DeclarationHandle.Create(Prefix + "three_label_product"),
                H("The bound and every equality case"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("For natural numbers t ≤ k, let A and B be arbitrary finite families of k-multisets on three "
                        + "labels such that every cross pair has intersection cardinality at least t. Let d = k-t and "
                        + "m = min(k, floor(3d/2)). The product of the family sizes is at most S^2, where S = "
                        + "choose(m+2,2) - 3 choose(m-d+1,2).")),
                    Paragraph(Text("Equality holds exactly when A and B are the same full slice. Its lower triple is "
                        + "nonnegative, its upper triple is obtained by adding d in each coordinate, and its lower sum "
                        + "is at most k. Subtracting that sum from k gives either m or min(k, ceil(3d/2)). All members "
                        + "have total multiplicity k.")),
                    Paragraph(Text("The endpoint t = 0 gives two copies of the full universe. At t = k the maximizing pairs are "
                        + "common singletons, including the one containing the empty multiset at k = 0. An empty "
                        + "family gives product zero, strictly below the maximum. For positive interior thresholds, "
                        + "the width budget and strict comparison force both width sums to be 3d at equality. The "
                        + "sharp critical-width result then classifies the pair."))
                ), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wang-hou-three-label-maximum"),
                DeclarationHandle.Create(Prefix + "three_label_maximum"),
                H("Attainment of the greatest product"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("For every t ≤ k, S^2 is the greatest element of the set of attainable products. The exact "
                        + "product bound applies to every feasible pair, and the balanced-slice construction supplies "
                        + "a pair attaining the bound."))
                ), DescribeRole.Theorem))));
}
