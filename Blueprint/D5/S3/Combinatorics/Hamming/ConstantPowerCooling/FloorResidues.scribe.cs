using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class FloorResiduesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FloorResidues.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Hamming/liuzhangyuzhangji2026optimalcpecc");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An incidence remainder gives a floor bound, and the first positive-remainder length has an exact two-class case.",
        H("Finite cooling-code bounds with a remainder"),
        Blocks(
            Describe.Lean(DescribeId.Create("finite-cpecc-floor-upper-bound"),
                DeclarationHandle.Create(Prefix + "finite_cpecc_support_floor_upper_bound"),
                H("The floor upper bound"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Let P be a finite indexed family of information classes on n points. Each word is a w-subset, each deletion of t points misses a word in every class, and words in different classes meet in at most one point. Put k = w + t. Assume k ≤ n, 1 ≤ t, t + 3 < w, 1 ≤ g, k − 1 divides n − g, and k(k + g − 2) ≤ 2B(w,t). Then the number of classes is at most the floor of n(n − g)/(k(k − 1)).")),
                    Paragraph(Text(
                    "Write R = (n − g)/(k − 1) and nR = kJ + s with 0 ≤ s < k. Select a k-clique from each of the b shadows containing one. A point covered r times has incidence deficit R − r and leave degree (g − 1) + (k − 1)(R − r). The threshold implies g < w because 2B(w,t) ≤ k(k + w − 3). Every supported point in a remaining shadow has degree at least w − 1, while a point of zero deficit has leave degree g − 1. Thus all remaining shadows lie on positive-deficit points. Twice the edge count of this induced leave is at most (k + g − 2)(k(J − b) + s), which is strictly less than 2B(w,t)(J − b + 1). Each remaining shadow uses at least B(w,t) distinct edges, so there are at most J − b remaining classes."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("first-positive-remainder-support-optimum"),
                DeclarationHandle.Create(Prefix + "first_positive_remainder_support_optimum"),
                H("Optimum at length 2k − 1"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Let k = w + t, 1 ≤ t, and t + 3 < w. If the number of pairs among 2k − 1 points is less than 3B(w,t), every support family on those points has at most two classes, and a two-class family exists. Two k-blocks meeting at one point give attainment by taking all w-subsets in each block.")),
                    Paragraph(Text(
                    "When every shadow is k-clique-free, three shadows would exceed the total pair count. When one shadow contains a k-clique, choose two points outside it and delete t other points outside it. A surviving word of any other class uses at most one point of the clique, so it must contain all w − 1 undeleted points outside it. Two other classes would share the chosen pair."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("first-positive-remainder-support-optimum-t2"),
                DeclarationHandle.Create(Prefix + "first_positive_remainder_support_optimum_t2"),
                H("Deletion size two"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For every w ≥ 6, the optimum at length 2w + 3 and deletion size two is exactly two. Here B(w,2) = w² and the strict threshold follows from the positive difference (w − 6)² + 7(w − 6) + 3 between 3w² and the ambient pair count."))),
                DescribeRole.Theorem)),
        []));
}
