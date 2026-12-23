using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SubspaceCodes;

internal sealed class WalshRankBoxDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact ordered rank-width repair by a tagged median",
        H("Exact ordered rank-width repair by a tagged median"), Blocks(
            Paragraph(Text("Wenlin Zhang (AlyciaBHZ) gave the tagged box optimizer in #41612. "
                + "The Walsh application uses Wenlin Zhang’s weighted kernel and parity-rank bound from #39758 "
                + "and the full-rank plateau and shift-window argument from #41548, delivered in #45273.")),
            Paragraph(Text("Written least-weight-repair statement and supplied-split formulation "
                + "https://github.com/the-omega-institute/trureturing/issues/39752#issuecomment-7502174246 "
                + "https://github.com/the-omega-institute/trureturing/issues/39752#issuecomment-7505524887. "
                + "Original Lean proof "
                + "https://github.com/the-omega-institute/trureturing/commit/756a64d1d145e8b47a2097cf3980d170b99a5c79")),
            Paragraph(Text("Let l and u be lower and upper endpoint functions over a linearly ordered field. "
                + "Choose finite index sets T and B with decidable index equality. The width of v is the sum of v on T "
                + "minus the sum on B. The cost at a cutoff z is the sum of max(lᵢ − z, 0) on T plus the sum "
                + "of max(z − uᵢ, 0) on B. Pool the lᵢ on T with left tags and the uᵢ on B with right tags. "
                + "The two tag images are disjoint even if T and B overlap, and equal endpoint values retain "
                + "their distinct tags. For any field-valued function on the tags, a sum over the pool equals "
                + "the sum over each tagged side added together. This identity requires no order on the field.")),
            Paragraph(Text("The cost equals the sum of max(e − z, 0) for all tagged endpoints e, plus |B|z "
                + "minus the sum of u on B. Each bottom term uses max(z − uᵢ, 0) = max(uᵢ − z, 0) + z − uᵢ. "
                + "If high and low disjointly cover the pool, |high| = |B|, high endpoints are ≥ c, and low endpoints "
                + "are ≤ c, the cost at c is the high endpoint sum minus the sum of u on B. For every other "
                + "cutoff z, the high terms dominate the signed differences e − z and the low terms are nonnegative. "
                + "The |high| cutoff terms cancel |B|z, so this same value bounds the cost everywhere. "
                + "This is the finite sum-of-largest-values variational formula, with the bottom upper-endpoint "
                + "sum subtracted.")),
            Paragraph(Text("The clamp and local exchange use only a linear order. The clamp at c is "
                + "max(lᵢ, min(uᵢ, c)). If lᵢ ≤ uᵢ, it belongs to [lᵢ, uᵢ] "
                + "by Mathlib’s Set.projIcc. If both endpoints increase weakly, the clamp increases weakly "
                + "at the same c by max_le_max and min_le_min. For two boxes with l₁ ≤ l₂ and u₁ ≤ u₂, "
                + "suppose x belongs to the first, y belongs to the second, and y ≤ x. "
                + "Transitivity gives l₁ ≤ l₂ ≤ y ≤ x ≤ u₁ and l₂ ≤ y ≤ x ≤ u₁ ≤ u₂, "
                + "so y belongs to the first box and x to the second. This includes ties. The local exchange "
                + "is the step used in the written sorting argument. Iterating it to sort arbitrary feasible labelings "
                + "and constructing the median split with the required center bounds remain written adapters.")),
            Describe.Lean(DescribeId.Create("walsh-rank-box-optimum"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SubspaceCodes/WalshRankBox.ordered_rank_box_optimum"),
                H("A supplied median split computes and attains the ordered box optimum"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Assume T and B have equal cardinalities and all boxes satisfy lᵢ ≤ uᵢ. "
                        + "A competitor v belongs to every box and admits a cutoff t with t ≤ vᵢ on T and "
                        + "vᵢ ≤ t on B. Assume c ≤ uᵢ on T, lᵢ ≤ c on B, and the weak split conditions above. "
                        + "The clamped vector belongs to every box and is separated by c. Its width is the high "
                        + "endpoint sum minus the sum of u on B, and this value is a lower bound for every such "
                        + "competitor. If both index sets are empty, the sums and the minimum are zero.")),
                    Paragraph(Text("For a competitor, sum max(lᵢ − t, 0) ≤ vᵢ − t on T and "
                        + "max(t − uᵢ, 0) ≤ t − vᵢ on B. Equal cardinalities cancel the cutoff terms, "
                        + "so the width bounds the cost. At the clamp the two pointwise bounds are equalities "
                        + "with cutoff c. These facts already prove the width comparison given only a cost comparison "
                        + "between c and t. The tagged split supplies that comparison for every t."))),
                DescribeRole.Theorem),
            Paragraph(Text("For max-coordinate repair of original weights w with radius r ≥ 0 and floor a, "
                + "use lᵢ = max(a, wᵢ − r) and uᵢ = wᵢ + r. Membership in these boxes is equivalent to "
                + "vᵢ ≥ a and |vᵢ − wᵢ| ≤ r. All boxes are nonempty exactly when a ≤ wᵢ + r for every i, "
                + "since r ≥ 0 gives wᵢ − r ≤ wᵢ + r. An empty box makes repair infeasible. "
                + "This allows the total residual weight to vary.")),
            Paragraph(Text("For the written sorting argument, order the indexed boxes by increasing original "
                + "weight wᵢ, retaining distinct indices at ties. Both lᵢ and uᵢ then increase weakly. "
                + "Given any feasible competitor, exchange each strictly inverted adjacent pair of entries "
                + "using the local exchange above. Each exchange preserves feasibility and decreases the number "
                + "of strictly inverted pairs by one, since contributions involving all other positions are unchanged. "
                + "The nonnegative integer inversion count forces termination in a weakly increasing vector. "
                + "The exchanges permute the entries, preserving their total and all rank-k subset sums as a multiset, "
                + "including their extrema. Thus minimizing over sorted feasible vectors gives the same minimum "
                + "as minimizing over all feasible competitors.")),
            Paragraph(Text("Fix a rank 0 ≤ k ≤ n among the n residual coordinates and put m = min(k, n − k). "
                + "In a sorted vector, any k positions j₁ < ⋯ < jₖ satisfy p ≤ jₚ ≤ n − k + p, so the "
                + "first k and last k positions attain the smallest and largest rank-k sums L and H. "
                + "If 2k > n, their overlap cancels in H − L. In every case the difference is the sum on T "
                + "minus the sum on B, where T consists of the last m positions and B the first m positions. "
                + "These sets are disjoint and both have cardinality m because 2m ≤ n. For m > 0, the largest "
                + "entry on B is a separating cutoff for a sorted competitor, since every entry on T is at least "
                + "that large. At m = 0 the cutoff conditions are vacuous.")),
            Paragraph(Text("For the written median construction, assume all boxes are nonempty and m > 0. "
                + "Set A = max of the lᵢ on B and D = min of the uᵢ on T. Ordered valid boxes give "
                + "A ≤ lⱼ ≤ uⱼ on T and uᵢ ≤ D on B, in particular A ≤ D. Sort the 2m tagged endpoints "
                + "into values e₁ ≤ ⋯ ≤ e₂ₘ, keeping equal values distinct by their tags. Take the first m tags "
                + "as low and the last m as high. At least m values are ≥ A (the top lowers), and at least m "
                + "values are ≤ D (the bottom uppers). Consequently eₘ₊₁ ≥ A and eₘ ≤ D. Together with "
                + "eₘ ≤ eₘ₊₁ and A ≤ D, this gives an intersection of [eₘ, eₘ₊₁] with [A, D]. "
                + "Choose c = max(A, eₘ) in that intersection. The tagged split has the required cardinalities, "
                + "disjointness, union and weak cutoff inequalities, including ties.")),
            Paragraph(Text("Since A ≤ c ≤ D, we have lᵢ ≤ c on B and c ≤ uⱼ on T. The clamp of each box "
                + "lies in that box by validity, is ≤ c on B and ≥ c on T, and is weakly increasing by endpoint "
                + "monotonicity. The supplied-split optimum therefore applies to every sorted competitor. "
                + "It yields the exact minimum W of H − L as the sum of the upper m tagged endpoint values "
                + "minus the sum of u on B, attained by this clamp. The permutation argument extends the "
                + "comparison to all feasible competitors. At m = 0 (k = 0 or k = n), take empty high and low "
                + "halves and arbitrary c. The clamp is still feasible and sorted, and the width and formula "
                + "are both zero.")),
            Paragraph(Text("With repaired residual total S and attained rank-k extrema L and H, a shifted "
                + "rank-k argument is t − S plus twice its subset sum. All rank-k arguments lie in [−a, a] "
                + "exactly when t ∈ [S − a − 2L, S + a − 2H], the exact closed window from the delivered "
                + "WeightedCircuitSharp result. The attained extrema force the two bounds and suffice for every "
                + "rank-k subset. This window is nonempty exactly when H − L ≤ a and a singleton at equality. "
                + "Given nonempty repair boxes, there is a feasible repair and free shift placing the full rank "
                + "on the plateau exactly when W ≤ a. Any plateau repair must have width at most a, hence W ≤ a. "
                + "Conversely the clamp has width W, so any shift in its window gives a witness. At k = 0 "
                + "both extrema are zero, and at k = n both equal S. The Walsh shift t and the separating "
                + "cutoff c play distinct roles.")),
            Paragraph(Text("This gives the exact radius-feasibility test for least maximum-coordinate repair "
                + "with freely adjusted shift. For 0 ≤ b ≤ a and a rank maximizing the binomial size on its "
                + "parity, the feasible clamp satisfies the floor condition of rank_plateau_attains, and a full-rank "
                + "plateau at any shift in the window attains the delivered parity-rank bound. The sorting, "
                + "admissible median extraction and Walsh application are written derivations outside the formalized "
                + "supplied-split optimizer. Fixed-total or fixed-shift repair is treated in #41649, and the converse at positive "
                + "saturation in #41698. General Walsh optimization and Bell routing are outside this result.")))));
}
