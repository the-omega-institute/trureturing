using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Semigroups;

internal sealed class WuRealWeightedResolventDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Semigroups/WuRealWeightedResolvent.";
    private static readonly LibraryNoteRef Wu = LibraryNoteRef.Create("D5/L/SpinModels/wu2026sharp");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Weighted real-shift bounds for physical resolvent words and a paired cubic tail estimate.",
        H("Weighted resolvent words on the positive real axis"),
        Blocks(
            Paragraph(Text("In the cubic setting of Wu’s equation (3.54), group the physical occupation basis " +
                "for one cold signed CAR mode and one tracial spectator by cold index. Set t = exp(−β/3), " +
                "S = diag(tI,I) and " +
                "Mₜ(X) = √S X √S. Use ordinary traces and write Wₜ(Y) = t³ ‖Y₀₀‖HS² + " +
                "t max(‖Y₀₁‖HS², ‖Y₁₀‖HS²) + ‖Y₁₁‖HS², with Hilbert–Schmidt norms on the blocks. " +
                "<https://arxiv.org/html/2610.33686v1#S3.E54>")),
            Entry("physical-real-resolvent-word", "realResolventWord", "Ordered real resolvent word",
                "With R = (sI+Mₜ(I))⁻¹ for a real shift s, the word is R Mₜ(A₀) R ⋯ Mₜ(Aₙ₋₁) R. " +
                "It contains n complex matrix insertions and n+1 resolvents.", DescribeRole.Definition),
            Entry("weighted-cycle-trace", "weighted_cycle_trace_individual_le", "Single weighted cycle",
                "For n ≥ 3 and 0 ≤ t ≤ 1, mark any two distinct positions a and b and put the same complex " +
                "matrix Y in both. The absolute spectator block trace of a cycle, weighted by t to the " +
                "number of positions with cold index 0, is at most 2 Wₜ(Y) P, where P is the product " +
                "of the individual operator norms of the complex insertions in the unmarked slots."),
            Paragraph(Text("For n ≥ 3 and 0 < t ≤ 1, the whole-word bounds for the same two marked positions " +
                "sum over 2ⁿ cold-label cycles, with a factor of two per cycle from the spectator trace. " +
                "For a Hermitian application, Y and all " +
                "unmarked insertions may be arbitrary Hermitian matrices, including a single repeated " +
                "center increment H. The two crossing block norms of Hermitian Y agree.")),
            Entry("small-real-shift", "norm_trace_realResolventWord_small", "Small real shifts",
                "For 0 ≤ s ≤ 1, s³ times the norm of the whole-word trace is at most " +
                "2^(n+1) Wₜ(Y) P/(s+t)."),
            Entry("large-real-shift", "norm_trace_realResolventWord_large", "Large real shifts",
                "For s ≥ 1, s³ times the norm of the whole-word trace is at most " +
                "2^(n+1) s^(2−n) Wₜ(Y) P."),
            Entry("paired-cubic-scalar-tail", "abs_pairedCubicScalar_le", "Paired cubic cancellation",
                "For s ≥ 1 and any four real aᵢ ∈ [0,1], the absolute difference between (s+1)⁻¹ and " +
                "s³ ∏ᵢ(s+aᵢ)⁻¹ is at most 4/s². This is the scalar pairing for the four resolvents of " +
                "a cubic cycle after extracting its sandwich power."),
            Paragraph(Text("The integrated second directional derivative theorem for the cubic matrix-log " +
                "trace remains to be proved.")))));

    private static DocumentBlock Entry(string id, string declaration, string title, string prose,
        DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Wu),
            Blocks(Paragraph(Text(prose))), role);
}
