using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances;

internal sealed class PrimeQuotientMarginCompressionDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Distances/PrimeQuotientMarginCompression.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphMetrics/khanhayathaidar2026adjacencyjoins");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "One margin per nonsingleton factor suffices in both reduced substitution programs.",
        H("All-k margin compression at prime quotients"),
        Blocks(
            Paragraph(Text(
                "A finite simple quotient has r children, t of them singleton. Fix a bit for each singleton and use two margins in 0 through k at every nonsingleton. "
                + "The true coordinate measures selected vertices outside the open neighborhood. The false coordinate measures selected vertices inside the closed neighborhood. "
                + "The cost adds the singleton bits and the Definition 3.1 child entries in the extended naturals. "
                + "A pair survives when its third-vertex distinction set contains only singletons. At metric distance at least three both endpoints must also be singleton. "
                + "The adjacency walls use the complement of the closed quotient neighborhood for the true coordinate and the open quotient neighborhood for the false coordinate.")),
            Describe.Lean(
                DescribeId.Create("prime-quotient-same-sign"),
                DeclarationHandle.Create(Owner + "sameSign"),
                H("Surviving couplings agree on one coordinate"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "If surviving pairs uv and uw have nonsingleton partners v and w, then neither partner distinguishes the other pair. "
                    + "By symmetry both pairs have the same adjacency type. In the metric case equality of distances gives equality of adjacency, and distance-one and distance-two pairs use the true and false coordinates respectively. "
                    + "Thus at a nonsingleton child all couplings to nonsingletons use a single active margin, with either choice allowed when there is no such coupling."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("prime-quotient-adjacency-budget"),
                DeclarationHandle.Create(Owner + "adjacency_budget_iff"),
                H("Adjacency feasibility at every finite budget"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For any fixed mask, target in 0 through k for each wall, and finite budget, a feasible full assignment within budget exists exactly when one does after normalization. "
                    + "Keep the enumerated active coordinate and set the inactive coordinate to the maximum of zero and all residual lower bounds from mixed pairs and retained walls. "
                    + "Every such bound is at most k. The replacement preserves the coupled constraints, satisfies the unary constraints and leaves the singleton-only tests in force. "
                    + "Monotonicity of each child entry means projection and extension can only lower the objective."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("prime-quotient-adjacency-optimum"),
                DeclarationHandle.Create(Owner + "adjacency_optimum_eq"),
                H("Exact reduced adjacency optimum"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For every target and every fixed singleton mask, the infimum of full feasible costs equals the infimum of normalized feasible costs in the extended naturals. "
                    + "A feasible normalized assignment has the cost of its full extension. Projection and extension provide the reverse inequality on optima. "
                    + "This includes both finite entries and infinity."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("prime-quotient-metric-budget"),
                DeclarationHandle.Create(Owner + "metric_budget_iff"),
                H("Metric feasibility at every finite budget"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "In a connected quotient the reduced metric program uses distance-one, distance-two and distant endpoint terms. "
                    + "For each fixed singleton mask and every finite budget, there is a feasible full assignment within budget exactly when there is a feasible normalized assignment within budget. "
                    + "Distant pairs involving a nonsingleton are deleted, and retained distant pairs are tested using the singleton bits."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("prime-quotient-metric-optimum"),
                DeclarationHandle.Create(Owner + "metric_optimum_eq"),
                H("Exact reduced metric optimum"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For a connected quotient and each fixed singleton mask, the infima of the original and normalized reduced metric costs agree in the extended naturals. "
                    + "The equality includes infeasibility and infinite child costs."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("prime-quotient-candidate-count"),
                DeclarationHandle.Create(Owner + "candidate_count"),
                H("Exact number of candidates before filtering"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For a fixed target, the number of masks and active-coordinate assignments is 2 to the power t times (k+1) to the power r−t. "
                    + "Each fixed mask gives (k+1) to the power r−t assignments. When every child is singleton there is one assignment per mask, and every singleton pair and applicable wall test still takes effect."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("prime-quotient-candidate-bound"),
                DeclarationHandle.Create(Owner + "candidate_count_le"),
                H("Candidate bound for positive k"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For k at least one, each binary choice has at most k+1 possibilities, so each target has at most (k+1) to the power r candidates."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "For finite nonempty factors and positive k, Theorem 5.3 and Corollary 5.4 of Khan, Hayat and Haidar give the external graph-objective transfer. "
                + "Minimize the reduced adjacency program over every mask for each target to obtain the graph table. "
                + "For a connected quotient with at least two vertices, minimizing the reduced metric program over every mask gives the k-metric optimum. "
                + "The Lean equalities apply to these reduced programs. "
                + "[Theorem 5.3](https://arxiv.org/html/2612.29991v1#S5.Thmtheorem3) · [Corollary 5.4](https://arxiv.org/html/2612.29991v1#S5.Thmtheorem4)")),
            Paragraph(Text(
                "At k=2 take P₄(K₂,K₁,K₂,K₁), with quotient vertices 0, 1, 2, 3 in path order. Each edge factor costs two when its outside margin is at most one and its inside margin is at most two. "
                + "With zero adjacency targets, the surviving pair tests are that the two inside margins plus the bit of vertex 3 sum to at least two, and that the outside margin of vertex 2 plus both singleton bits sums to at least two. "
                + "The second test forces a singleton, and choosing vertex 3 suffices for optimum five. The metric program keeps only the inside-margin test, which admits both bits zero and optimum four.")),
            Paragraph(Text(
                "For each candidate, scan all pairs against all third vertices, scan the two wall sets per vertex, accumulate the unary maxima and sum the feasible child costs. "
                + "This uses O(r³) word operations per candidate. Metric preprocessing also uses O(r³) operations, absorbed by the nonempty candidate set. "
                + "For a fixed target the count is O(r³ · 2ᵗ · (k+1)ʳ⁻ᵗ). All (k+1)² adjacency targets plus the fixed metric target at a prime root give O(r³(k+1)^(r+2)) operations per prime node.")),
            Paragraph(Text(
                "Use the modular decomposition of Remark 6.4, Θ(log n)-bit words, 1 ≤ k ≤ n, constant-time access to addressable child and target tables, and an infinity flag. "
                + "For modular width w ≥ 4, the resulting analytic count is O(n + m + nk² + n w³(k+1)^(w+2)), improving the exponent 2w to w+2. "
                + "The quotient construction uses O(n + m + wn) operations, and the leaf, series and parallel computations use O(nk²). "
                + "Without prime nodes the source count is O(n + m + nk²). "
                + "[Remark 6.4](https://arxiv.org/html/2612.29991v1#S6.Thmtheorem4) · [Section 9](https://arxiv.org/html/2612.29991v1#S9.SSx1)"))),
        []));
}
