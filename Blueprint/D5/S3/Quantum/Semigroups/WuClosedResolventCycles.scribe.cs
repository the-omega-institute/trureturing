using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Semigroups;

internal sealed class WuClosedResolventCyclesDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Semigroups/WuClosedResolventCycles.";
    private static readonly LibraryNoteRef Wu = LibraryNoteRef.Create("D5/L/SpinModels/wu2026sharp");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Weighted closed-cycle expansions and high-contour bounds for physical resolvent insertion words.",
        H("Weighted resolvent words on the high Gibbs contour"),
        Blocks(
            Paragraph(Text("In the exponent-three specialization of Wu v1, Remark 3.15, equation (3.54), " +
                "take one cold signed CAR mode and one tracial spectator. Put t = exp(−β/3) and group the " +
                "physical occupation basis by cold index, with spectator blocks of size two. " +
                "Write S = diag(tI,I), Mₜ(X) = √S X √S and R₀(z) = (zI − Mₜ(I))⁻¹. " +
                "All traces are ordinary matrix traces. <https://arxiv.org/html/2610.33686v1#S3.E54>")),
            Entry("two-marked-cycle-weights", "two_marked_cycle_weights_le", "Two marked edges on a closed cycle",
                "For a cycle of length m ≥ 3, give each low–low edge weight 3, each crossing weight 1, " +
                "and each high–high edge weight 0. The sum for any two distinct marked edges is at most " +
                "twice the number of low positions. Two low–low edges require at least three low positions, " +
                "even when the marks are adjacent across the wraparound. Two crossings can share one low position."),
            Entry("weighted-cycle-block-product", "weighted_cycle_block_product_le", "Weighted product of physical blocks",
                "For 0 ≤ t ≤ 1, the Gibbs sandwich supplies one factor of t per low position. With Y in both " +
                "marked slots, this power times the product of all cycle block operator norms is bounded by " +
                "Wₜ(Y) times the product of the physical operator norms of the unmarked matrices. " +
                "Here Wₜ(Y) = t³ ‖Y₀₀‖HS² + t max(‖Y₀₁‖HS², ‖Y₁₀‖HS²) + ‖Y₁₁‖HS². " +
                "The spectator trace contributes a factor of two, giving the weighted bound " +
                "2 δ^(m−2) Wₜ(Y) for a single cycle trace when the unmarked norms are at most δ."),
            Entry("trace-resolvent-word-expansion", "trace_resolventWord_eq_sum", "Exact trace expansion at every positive length",
                "For t ≥ 0 and m ≥ 1, take any cold block-scalar matrix R and form the word " +
                "R Mₜ(A₀) R ⋯ Mₜ(Aₘ₋₁) R. Its trace is a sum over all assignments of low and high labels " +
                "to the m cycle positions. Each summand is the ordered spectator block trace times t to the " +
                "number of low positions and times one scalar of R per position, with an extra scalar at the " +
                "starting position. Taking r₀ = (z−t)⁻¹ and r₁ = (z−1)⁻¹ gives the actual unperturbed " +
                "inverse R₀(z) whenever z differs from t and 1."),
            Entry("ordered-high-contour-traces", "norm_highOrderedTrace_le", "Ordered insertions on the high circle",
                "For 0 ≤ t ≤ 1/32 and |z−1| = 1/2, both resolvent scalars have norm at most 3. " +
                "Summing the bounds for the 2^m cycles of a word with m ≥ 3 gives " +
                "6^(m+1) δ^(m−2) Wₜ(Y) for one placement of the two Y factors. " +
                "Summing over all m(m−1) ordered pairs of distinct slots multiplies the bound by m(m−1). " +
                "The unmarked matrices may depend on the pair and slot, with each operator norm bounded by δ."),
            Entry("high-contour-absolute-sum", "highContourSeries_summable_bound", "Absolute summation of the contour terms",
                "Multiply the ordered trace by K(z) = 3z³ log z using the principal complex logarithm. " +
                "For length m = j+3, integrate around |z−1| = 1/2 and normalize by 1/(2πi). " +
                "The kernel norm is at most 11 on the circle. The norm of the normalized term is bounded by " +
                "33 (j+3)(j+2) 6^(j+3) δ^(j+1) Wₜ(Y). For 0 ≤ δ ≤ 1/16, comparison with the " +
                "geometric moment Σⱼ (j+3)(j+2) 2^(−j) = 28 bounds the sum of the term norms by " +
                "199584 δ Wₜ(Y)."),
            Entry("high-contour-series-integral", "highContourSeries_eq_integral", "Circle integral of the summed traces",
                "Under the same bounds, the series of kernel-weighted ordered traces converges uniformly " +
                "on the high circle. The finite integrands are continuous there, and the sum of their normalized " +
                "circle integrals equals the normalized circle integral of the pointwise series."),
            Entry("physical-high-contour-bound", "highHessianContourSeries_alpha_bound", "Wu coefficient bound for the physical insertion series",
                "Put the same physical center perturbation H in every unmarked slot and Y in the two marked slots. " +
                "For 0 < t ≤ 1/32 and ‖H‖ₒₚ ≤ 1/16, Wu’s coefficient α(1/t) lies in [0, 1/4]. " +
                "The norm of the complex series multiplied by this coefficient is at most " +
                "50000 ‖H‖ₒₚ Wₜ(Y)."),
            Paragraph(Text("The identification of the contour series with the change in the second directional " +
                "derivative of the high-root matrix-log trace between I and I+H remains to be formalized.")))));

    private static DocumentBlock Entry(string id, string declaration, string title, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Wu),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
