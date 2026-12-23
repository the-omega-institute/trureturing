using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SetFamily;

internal sealed class WangHouThreeLabelSlicesDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/wanghou2024crossintersecting");
    private const string Prefix = "D5/S3/Combinatorics/SetFamily/WangHouThreeLabelSlices.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cross-intersection on three labels gives a width budget and an exact count of the containing box slice.",
        H("Multiplicity slices of three-label multiset families"),
        Blocks(
            Describe.Lean(DescribeId.Create("wang-hou-is-k-family"),
                DeclarationHandle.Create(Prefix + "IsKFamily"),
                H("Uniform families"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("For any label type, a finite family is uniform of size k if every member has total "
                        + "multiplicity k."))
                ), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("wang-hou-cross-intersects"),
                DeclarationHandle.Create(Prefix + "CrossIntersects"),
                H("Cross-intersection"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("For any label type with decidable equality, every opposite pair has multiset intersection "
                        + "of cardinality at least t. The intersection takes the smaller multiplicity at each label."))
                ), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("wang-hou-m"),
                DeclarationHandle.Create(Prefix + "M"),
                H("Three labels"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("The label set is Fin 3. Its three indices represent the three arbitrary labels in the "
                        + "problem."))
                ), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("wang-hou-card-eq-sum"),
                DeclarationHandle.Create(Prefix + "card_eq_sum"),
                H("Multiplicity sum"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("The total multiplicity of any multiset on three labels is the sum of its three counts."))
                ), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wang-hou-fin3-cases"),
                DeclarationHandle.Create(Prefix + "fin3_cases"),
                H("The three indices"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("Every index of Fin 3 equals 0, 1, or 2."))
                ), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wang-hou-count-gap"),
                DeclarationHandle.Create(Prefix + "countGap"),
                H("Absolute count difference"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("For natural counts a and b, add the truncated differences a minus b and b minus a."))
                ), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("wang-hou-max-gap"),
                DeclarationHandle.Create(Prefix + "maxGap"),
                H("Largest coordinate gap"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("Take the greatest of the three absolute count differences between two multisets."))
                ), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("wang-hou-deficit-eq-max-gap"),
                DeclarationHandle.Create(Prefix + "deficit_eq_max_gap"),
                H("Intersection deficit"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("If x and y both have cardinality k, the deficit k minus the cardinality of their "
                        + "intersection equals their largest coordinate gap. The three signed differences sum to zero, "
                        + "so the positive and negative totals match and at least one of the two signs has at most one "
                        + "coordinate."))
                ), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wang-hou-intersection-ge-iff"),
                DeclarationHandle.Create(Prefix + "intersection_ge_iff"),
                H("Equivalent pointwise inequalities"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("For two multisets of size k and t at most k, intersection of size at least t is equivalent "
                        + "to both directed count inequalities at each label with allowance k minus t."))
                ), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wang-hou-uniform-universe"),
                DeclarationHandle.Create(Prefix + "uniformUniverse"),
                H("All multisets of fixed size"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("Take the image of the finite symmetric power under its underlying multiset map."))
                ), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("wang-hou-mem-uniform-universe"),
                DeclarationHandle.Create(Prefix + "mem_uniformUniverse"),
                H("Membership in the universe"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("A multiset belongs to the uniform universe exactly when its cardinality is k."))
                ), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wang-hou-card-uniform-universe"),
                DeclarationHandle.Create(Prefix + "card_uniformUniverse"),
                H("Size of the universe"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("The uniform universe on three labels has cardinality choose(k+2,2), by Mathlib's "
                        + "symmetric-power enumeration."))
                ), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wang-hou-box-slice"),
                DeclarationHandle.Create(Prefix + "boxSlice"),
                H("A full multiplicity slice"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("Filter the uniform universe by the inclusive lower and upper bounds on the count of each "
                        + "label."))
                ), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("wang-hou-mem-box-slice"),
                DeclarationHandle.Create(Prefix + "mem_boxSlice"),
                H("Membership in a slice"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("Membership is equivalent to total multiplicity k and satisfaction of both endpoint "
                        + "inequalities at every label."))
                ), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wang-hou-card-zero-based-slice-add"),
                DeclarationHandle.Create(Prefix + "card_zeroBasedSlice_add"),
                H("Disjoint cap excesses"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("Let s be the total multiplicity and w the three upper caps, with all lower endpoints zero. "
                        + "Assume each cap is at most s and every pair of distinct caps sums to at least s. The slice "
                        + "size plus the sum of choose(s-w(i)+1,2) over the three labels equals choose(s+2,2). A cap "
                        + "violation can be translated by removing w(i)+1 copies of label i. Two distinct cap "
                        + "violations cannot occur in the same multiset."))
                ), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wang-hou-of-counts"),
                DeclarationHandle.Create(Prefix + "ofCounts"),
                H("Recovering a multiset from its counts"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("Use Mathlib's symmetric-power equivalence for the natural-valued count triple at its own "
                        + "total multiplicity."))
                ), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("wang-hou-card-of-counts"),
                DeclarationHandle.Create(Prefix + "card_ofCounts"),
                H("Cardinality of the reconstructed multiset"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("The multiset reconstructed from a count triple has cardinality equal to the sum of the "
                        + "counts."))
                ), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wang-hou-lower"),
                DeclarationHandle.Create(Prefix + "lower"),
                H("Actual coordinate minima"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("For each label, take the minimum of its multiplicities over the given nonempty family."))
                ), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("wang-hou-upper"),
                DeclarationHandle.Create(Prefix + "upper"),
                H("Actual coordinate maxima"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("For each label, take the maximum of its multiplicities over the given nonempty family."))
                ), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("wang-hou-width"),
                DeclarationHandle.Create(Prefix + "width"),
                H("Actual coordinate widths"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("At each label, subtract the actual minimum from the actual maximum."))
                ), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("wang-hou-level"),
                DeclarationHandle.Create(Prefix + "level"),
                H("Translated total multiplicity"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("Subtract the sum of the actual minima from k."))
                ), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("wang-hou-card-box-slice-translate"),
                DeclarationHandle.Create(Prefix + "card_boxSlice_translate"),
                H("Translation to zero lower bounds"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("If the lower bounds sum to at most k and each is at most its upper bound, subtracting the "
                        + "multiset of lower counts gives a bijection to the zero-based slice with the translated "
                        + "total and the coordinate widths. Hence the slice cardinalities agree."))
                ), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wang-hou-subset-box-slice"),
                DeclarationHandle.Create(Prefix + "subset_boxSlice"),
                H("The actual box contains the family"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("Every nonempty k-uniform family is contained in the full slice between its actual "
                        + "coordinate extrema."))
                ), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wang-hou-width-add-lower"),
                DeclarationHandle.Create(Prefix + "width_add_lower"),
                H("Width and lower endpoint"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("For a nonempty family, each actual lower endpoint plus its width is the actual upper "
                        + "endpoint."))
                ), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wang-hou-actual-slice-range"),
                DeclarationHandle.Create(Prefix + "actual_slice_range"),
                H("Actual endpoint attainment"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("For a nonempty k-uniform family, the translated level is at least each individual width and "
                        + "at most the sum of any two distinct widths. A member attaining one maximum gives the first "
                        + "inequality. A member attaining the minimum in the remaining coordinate gives the second."))
                ), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wang-hou-sum-lower-le"),
                DeclarationHandle.Create(Prefix + "sum_lower_le"),
                H("Sum of the actual minima"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("For a nonempty k-uniform family, its three minima sum to at most k."))
                ), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wang-hou-card-actual-box-slice"),
                DeclarationHandle.Create(Prefix + "card_actual_boxSlice"),
                H("Size of the actual containing slice"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("For a nonempty k-uniform family, write s for the translated level and w for the widths. The "
                        + "actual containing slice has choose(s+2,2) minus the sum of choose(s-w(i)+1,2) members."))
                ), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wang-hou-cross-iff-actual-endpoints"),
                DeclarationHandle.Create(Prefix + "cross_iff_actual_endpoints"),
                H("Cross-intersection through endpoints"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("For nonempty k-uniform families A and B and t at most k, cross-intersection holds exactly "
                        + "when each upper endpoint of A is at most the corresponding lower endpoint of B plus k minus "
                        + "t, and each upper endpoint of B satisfies the same inequality against A."))
                ), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wang-hou-width-budget"),
                DeclarationHandle.Create(Prefix + "width_budget"),
                H("Combined width budget"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("For two nonempty cross-t-intersecting k-uniform families with t at most k, the sum of their "
                        + "six actual widths is at most six times k minus t, with the difference taken before "
                        + "multiplication."))
                ), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wang-hou-width-penalty"),
                DeclarationHandle.Create(Prefix + "widthPenalty"),
                H("Squared width differences"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("Sum the three squared pairwise width differences in the integers."))
                ), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("wang-hou-width-penalty-nonneg"),
                DeclarationHandle.Create(Prefix + "widthPenalty_nonneg"),
                H("Nonnegative width penalty"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("The squared width differences sum to a nonnegative integer."))
                ), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wang-hou-card-zero-based-slice-quadratic"),
                DeclarationHandle.Create(Prefix + "card_zeroBasedSlice_quadratic"),
                H("Quadratic slice size"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("Under the two hypotheses of the disjoint cap count, write W for the sum of the caps and P "
                        + "for the width penalty. Twelve times the zero-based slice size equals (W+3)^2 + 3 - "
                        + "3(2s-W)^2 - 2P, with arithmetic in the integers."))
                ), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wang-hou-actual-card-quadratic"),
                DeclarationHandle.Create(Prefix + "actual_card_quadratic"),
                H("Quadratic size of the actual slice"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("For every nonempty k-uniform family the same quadratic identity counts the full slice of "
                        + "its actual box, using its translated level, actual width sum, and squared width "
                        + "differences."))
                ), DescribeRole.Theorem))));
}
