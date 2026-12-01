using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Semigroups;

internal sealed class WuRealResolventExpansionDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Semigroups/WuRealResolventExpansion.";
    private static readonly LibraryNoteRef Wu = LibraryNoteRef.Create("D5/L/SpinModels/wu2026sharp");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Absolutely convergent four-resolvent expansion and weighted real-shift bounds in physical occupation coordinates.",
        H("Four-resolvent expansion on the real axis"),
        Blocks(
            Paragraph(Text("For the exponent-three setting of Wu, arXiv:2610.33686v1, Remark 3.15, equation (3.54), " +
                "use the four occupation states of one cold signed CAR mode and one tracial spectator. In cold-first " +
                "block order, put S = diag(tI,I) and Mₜ(X) = √S X √S for t > 0. Write Rₕ = (Mₜ(I+H)+sI)⁻¹ " +
                "and R₀ = (S+sI)⁻¹ for a nonnegative real shift s. Matrix norms are operator norms and traces are " +
                "ordinary traces. <https://arxiv.org/html/2610.33686v1#S3.E54>")),
            Entry("perturbed-word", "perturbedWord", "Four perturbed resolvents",
                "For an ordered triple X = (X₀,X₁,X₂) of occupation matrices, Pₕ(X) is " +
                "Rₕ Mₜ(X₀) Rₕ Mₜ(X₁) Rₕ Mₜ(X₂) Rₕ.", DescribeRole.Definition),
            Entry("signed-occupation-word", "signedWord", "Signed term at a placement",
                "For a placement r = (r₀,r₁,r₂,r₃) of nonnegative insertion counts, put |r| = r₀+r₁+r₂+r₃ " +
                "and L(j) = R₀(Mₜ(H)R₀)^j. The term is (−1)^|r| L(r₀) Mₜ(X₀) L(r₁) Mₜ(X₁) L(r₂) Mₜ(X₂) L(r₃). " +
                "The placement (0,0,0,0) gives P₀(X).", DescribeRole.Definition),
            Entry("four-resolvent-sum", "hasSum_signedWord", "Absolute convergence on four indices",
                "For every t > 0, s ≥ 0, complex occupation matrix H with ‖H‖ₒₚ < 1, and arbitrary ordered " +
                "triple X of complex occupation matrices, the signed terms sum to Pₕ(X) over ℕ⁴ and their " +
                "operator norms are summable. With D = (S+sI)¹ᐟ², the normalized perturbation " +
                "D⁻¹ Mₜ(H) D⁻¹ has operator norm at most ‖H‖ₒₚ, so each inverse admits a Neumann series."),
            Entry("physical-insertion-orders", "orderedThird_eq_sum_perturbedWord", "The three mixed insertion orders",
                "At A = Mₜ(I+H), the ordered resolvent sum with one Mₜ(K) and two Mₜ(Y) is the sum of Pₕ(X) " +
                "over the three placements of K among two copies of Y. The identity holds for all real t and s " +
                "and all complex occupation matrices H, K and Y, with the Lean matrix inverse convention."),
            Entry("trace-reindexing", "trace_reindex_perturbedWord", "Trace in four reindexed coordinates",
                "For any relabeling of the occupation states by Fin 4, all real t and s, and arbitrary complex " +
                "occupation matrices H and X₀,X₁,X₂, the word with each sandwiched matrix relabeled has the " +
                "same trace as Pₕ(X)."),
            Entry("real-shift-bounds", "norm_trace_perturbedWord_bounds", "Small shifts and the large-shift remainder",
                "For 0 < t ≤ 1, s ≥ 0, and 2‖H‖ₒₚ < 1, take arbitrary complex occupation matrices H, K and Y " +
                "and any ordering X with K in one slot and Y in the other two. Put G = (1−2‖H‖ₒₚ)⁻⁴ and " +
                "W = 16 Wₜ(Y) ‖K‖ₒₚ. Then s³ |Tr Pₕ(X)| ≤ WG/(s+t) for s ≤ 1, and " +
                "s³ |Tr Pₕ(X)−Tr P₀(X)| ≤ W(G−1)/s² for s ≥ 1. Here Wₜ(Y) = t³ ‖Y₀₀‖HS² + " +
                "t max(‖Y₀₁‖HS², ‖Y₁₀‖HS²) + ‖Y₁₁‖HS², using Hilbert–Schmidt norms on the cold blocks."))));

    private static DocumentBlock Entry(string id, string declaration, string title, string prose,
        DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Wu),
            Blocks(Paragraph(Text(prose))), role);
}
