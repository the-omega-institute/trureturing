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
            Paragraph(Text("For the written Walsh adapter, fix a rank k among n residual coordinates and put "
                + "m = min(k, n − k). After sorting, the largest and smallest rank-k sums differ by the sum of the "
                + "largest m coordinates minus that of the smallest m coordinates. If k > n/2, the middle "
                + "coordinates common to both sums cancel. With residual total S and attained rank-k extrema "
                + "L and H, the exact closed shift window from the delivered WeightedCircuitSharp result is "
                + "t ∈ [S − a − 2L, S + a − 2H]. It is nonempty exactly when H − L ≤ a and a singleton at equality. "
                + "The Walsh shift t in this window is separate from the competitor’s separating cutoff.")),
            Paragraph(Text("For max-coordinate repair of original weights w with radius r ≥ 0 and floor a, "
                + "use lᵢ = max(a, wᵢ − r) and uᵢ = wᵢ + r. This allows the total residual weight to vary. "
                + "Both endpoints increase weakly with the original coordinate wᵢ. "
                + "For 0 ≤ b ≤ a and a rank maximizing the binomial size on its parity, a full-rank plateau "
                + "at an admissible free shift attains the delivered parity-rank bound. The sorting and "
                + "admissible median construction remain necessary to apply the conditional optimizer to arbitrary "
                + "weights. Fixed-total or fixed-shift repair is treated in #41649, and the converse at positive "
                + "saturation in #41698. General Walsh optimization and Bell routing are outside this result.")))));
}
