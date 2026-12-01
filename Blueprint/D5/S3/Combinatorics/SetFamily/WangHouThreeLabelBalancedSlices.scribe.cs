using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SetFamily;

internal sealed class WangHouThreeLabelBalancedSlicesDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/wanghou2024crossintersecting");
    private const string Prefix = "D5/S3/Combinatorics/SetFamily/WangHouThreeLabelBalancedSlices.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Balanced full slices realize the optimal family size at critical total width.",
        H("Balanced slices and equality at critical total width"),
        Blocks(
            Describe.Lean(DescribeId.Create("wang-hou-best-level"),
                DeclarationHandle.Create(Prefix + "bestLevel"),
                H("Clipped floor"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("The smaller of k and the floor of 3d/2."))
                ), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("wang-hou-other-best-level"),
                DeclarationHandle.Create(Prefix + "otherBestLevel"),
                H("Clipped ceiling"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("The smaller of k and the ceiling of 3d/2."))
                ), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("wang-hou-best-size"),
                DeclarationHandle.Create(Prefix + "bestSize"),
                H("Sharp single-family size"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("For m equal to the clipped floor, set S = choose(m+2,2) - 3 choose(m-d+1,2), using natural "
                        + "subtraction. In the theorem range d ≤ k, one has m ≥ d and the binomial difference is "
                        + "nonnegative."))
                ), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("wang-hou-best-level-range"),
                DeclarationHandle.Create(Prefix + "best_level_range"),
                H("Clipped floor lies between d and 2d"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("For d at most k, the clipped floor is at least d and at most 2d."))
                ), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wang-hou-card-best-slice"),
                DeclarationHandle.Create(Prefix + "card_bestSlice"),
                H("Size at the clipped floor"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("For d at most k, the zero-based box with three caps d and total multiplicity equal to the "
                        + "clipped floor has cardinality S."))
                ), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wang-hou-best-size-quadratic"),
                DeclarationHandle.Create(Prefix + "bestSize_quadratic"),
                H("Quadratic formula for the sharp size"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("For d at most k, twelve times S equals (3d+3)^2 + 3 - 3(2m-3d)^2 in the integers."))
                ), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wang-hou-card-le-best-size-of-width-sum"),
                DeclarationHandle.Create(Prefix + "card_le_bestSize_of_width_sum"),
                H("Optimal size at width sum 3d"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("Let A be nonempty and k-uniform, with d at most k and actual total width 3d. Its "
                        + "cardinality is at most S. Equality is equivalent to A filling its actual box slice, every "
                        + "width equalling d, and its translated level equalling one of the two clipped centre levels.")),
                    Paragraph(Text("The quadratic slice identity subtracts a squared penalty for the level and another for "
                        + "unequal widths. Among integer levels at most k, the clipped floor and ceiling minimize the "
                        + "first penalty. The second penalty vanishes exactly for three equal widths."))
                ), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wang-hou-balanced-slice-attains"),
                DeclarationHandle.Create(Prefix + "balanced_slice_attains"),
                H("Every listed balanced slice attains S"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("Let t be at most k and put d = k-t. Take any nonnegative lower triple whose sum is at most "
                        + "k, and whose translated level is one of the two clipped centre levels. The full box slice "
                        + "between these lower counts and the lower counts plus d has uniform size k, is "
                        + "cross-t-intersecting with itself, and has cardinality S."))
                ), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wang-hou-exists-sharp-pair"),
                DeclarationHandle.Create(Prefix + "exists_sharp_pair"),
                H("A pair at the claimed product"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("For t at most k, there is a k-uniform family cross-t-intersecting with itself and with "
                        + "squared cardinality S^2. One may put the entire lower-count shift k-m in the first label."))
                ), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wang-hou-critical-width-product"),
                DeclarationHandle.Create(Prefix + "critical_width_product"),
                H("The sharp product at width sums 3d"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("Let t be at most k and let A and B be nonempty k-uniform cross-t-intersecting families. If "
                        + "both actual total widths equal 3d, their product is at most S^2. Equality is equivalent to "
                        + "A and B both being the same full slice between a nonnegative lower triple and that triple "
                        + "plus d, with lower sum at most k and one of the two specified translated levels.")),
                    Paragraph(Text("Equality in the product forces equality in both individual size bounds. The endpoint "
                        + "inequalities with all widths d force the two lower triples to coincide. The balanced-slice "
                        + "result proves the converse."))
                ), DescribeRole.Theorem))));
}
