using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SubspaceCodes;

internal sealed class WalshFixedMassDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Fujishige =
        LibraryNoteRef.Create("D5/L/Combinatorics/fujishige1980lexicographically");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact Walsh shift repair at a prescribed total",
        H("Exact Walsh shift repair at a prescribed total"), Blocks(
            Paragraph(Text("Wenlin Zhang (AlyciaBHZ) gave the fixed-total clamp and the signed positive-part proof "
                + "in #41649. Fujishige's lexicographically optimal polymatroid bases provide a literature "
                + "antecedent for the equal-total comparison. For a finite ground set U, assume lᵢ ≤ uᵢ "
                + "for every i ∈ U and Σᵢ∈U lᵢ ≤ S ≤ Σᵢ∈U uᵢ. Subtract the lower endpoints and put dᵢ = uᵢ − lᵢ. "
                + "The translated feasible vectors are the bases of the truncated modular rank function "
                + "A ↦ min(Σᵢ∈A dᵢ, S − Σᵢ∈U lᵢ). When lower endpoints vary, the unshifted vectors are "
                + "the bases of the submodular function obtained by adding the modular lower sums. "
                + "The rank equivalence below is derived directly in the original signed coordinates. "
                + "https://github.com/the-omega-institute/trureturing/commit/21e0136087e1cbd30a0d0da9148251332d8bf2cf")),
            Describe.Lean(DescribeId.Create("walsh-fixed-mass-clamp"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SubspaceCodes/WalshFixedMass.exists_mass_clamp"),
                H("One clamp level realizes the prescribed total"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Let U be any finite set and clamp one level m by xᵢ = max(lᵢ, min(uᵢ, m)). "
                    + "There is a level with sum S and lᵢ ≤ xᵢ ≤ uᵢ on U exactly when lᵢ ≤ uᵢ on U and S lies "
                    + "between the endpoint sums. The sum is continuous in m and saturates at the two endpoint sums. "
                    + "Conversely, coordinate membership implies interval consistency, and summing both coordinate "
                    + "bounds gives the total bounds. The empty set has S = 0 and admits every level. "
                    + "Ties, point intervals and either endpoint mass are allowed."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("walsh-fixed-mass-rank-extrema"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SubspaceCodes/WalshFixedMass.clamp_rank_extrema"),
                H("The clamp contracts ranked subset sums"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Fujishige),
                Blocks(Paragraph(Text("For any box competitor y, Σ_U xᵢ ≤ Σ_U yᵢ holds exactly when every A ⊆ U "
                    + "has a subset B ⊆ U of the same cardinality with Σ_A xᵢ ≤ Σ_B yᵢ. The reverse total "
                    + "inequality is equivalent to the corresponding reversed subset comparison, with its own "
                    + "choice of B. Each converse takes A = U, which forces B = U even on the empty "
                    + "carrier. At equal totals both comparisons hold, so the minimum rank sum increases and "
                    + "the maximum decreases simultaneously at every rank.")),
                    Paragraph(Text("For thresholds h ≥ m, the upper positive parts max(xᵢ − h, 0) are minimized "
                    + "coordinatewise by the clamp. For h ≤ m this holds for the lower parts max(h − xᵢ, 0). "
                    + "Upper minus lower equals xᵢ − h. Comparing totals controls that signed term and cancels it "
                    + "at equal mass. A largest-sum subset of y of any given size admits a separating threshold "
                    + "by exchange, with weak inequalities at ties. At that threshold its sum minus the size times "
                    + "the threshold equals the total upper positive part. The corresponding quantity for A is "
                    + "bounded by the clamp's total upper positive part. Negating the intervals and vectors gives "
                    + "the lower comparison."))),
                DescribeRole.Theorem),
            Paragraph(Text("For each rank k, plateau half-width a and shift t, use the two inequalities on every "
                + "A ⊆ U with |A| = k. They are S − a − 2Σ_A xᵢ ≤ t and t ≤ S + a − 2Σ_A xᵢ, "
                + "equivalently |t − S + Σ_A 2xᵢ| ≤ a. The sign is positive on A and negative on U outside A. "
                + "The lower subset comparison bounds the left endpoint of the shift window from above, and the "
                + "upper comparison bounds its right endpoint from below. The clamp's window contains the entire "
                + "window of every same-total box competitor. The clamp is itself a competitor, so membership in "
                + "its window is equivalent to existence of such a competitor at that shift. The one level is chosen "
                + "before k, a and t. At unattained ranks the universal conditions on subsets are vacuous.")),
            Paragraph(Text("For original weights w, retain floor a and repair radius r ≥ 0. Set lᵢ = max(a, wᵢ − r) "
                + "and uᵢ = wᵢ + r. The box is consistent when a ≤ wᵢ + r on U, and membership is exactly "
                + "xᵢ ≥ a and |xᵢ − wᵢ| ≤ r. Assume Σ_U lᵢ ≤ S ≤ Σ_U uᵢ. One repair with these coordinate "
                + "bounds and total S satisfies the signed plateau inequalities at precisely those pairs k, t "
                + "attainable by some repair with the same bounds and total. A free shift amounts to existence "
                + "of t. On a full finite carrier, with 0 ≤ b ≤ a and a valid rank, the plateau hypothesis gives "
                + "the binomial-multiplicity attainment in WeightedCircuitSharp.rank_plateau_attains.")),
            Paragraph(Text("For w = (1, 1, 4), floor 1 and rank 1, the minimum free-total, free-shift radius is 1. "
                + "At radius r, the third entry is at least 4 − r and the first two are at most 1 + r. "
                + "A rank-one plateau requires a spread of at most 1, giving r ≥ 1. The repair (2, 2, 3) "
                + "works at shift 2. With total 6 and free shift, that spread forces the third entry to be at most "
                + "8/3, giving r ≥ 4/3. The repair (5/3, 5/3, 8/3) works at shift 5/3. "
                + "With total 6 and shift 2, the signed residual requires the third entry to be at most 5/2, "
                + "giving r ≥ 3/2. The repair (7/4, 7/4, 5/2) works at shift 2.")),
            Paragraph(Text("The criterion concerns literal central-plateau feasibility under a prescribed sum. "
                + "Positive-saturation inversion and general weighted equality classification remain open here. "
                + "A physical constraint that fixes the total is a separate model assumption.")))));
}
