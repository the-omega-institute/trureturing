using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Semigroups;

internal sealed class WuColdLogHessianBoundDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Semigroups/WuColdLogHessianBound.";
    private static readonly LibraryNoteRef Wu = LibraryNoteRef.Create("D5/L/SpinModels/wu2026sharp");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A uniform bound of 784 for the coefficient-scaled physical mixed CFC derivative and Hessian variation.",
        H("Cold cubic trace-log Hessian"),
        Blocks(
            Paragraph(Text("In the exponent-three setting of Wu, arXiv:2610.33686v1, Remark 3.15, equation (3.54), " +
                "use complex matrices on the four occupation states of one cold signed CAR mode and one tracial " +
                "spectator. Group by the cold index and set t = exp(−β/3), S = diag(tI,I), and " +
                "Mₜ(X) = √S X √S. The trace is the ordinary matrix trace. " +
                "<https://arxiv.org/html/2610.33686v1#S3.E54>")),
            Entry("physical-cubic-log", "coldLog", "Physical cubic CFC trace logarithm",
                "For A = Mₜ(I+H), Fₜ(H) is Re Tr(3 A³ log A), with log A given by the continuous " +
                "functional calculus of the real logarithm (CFC.log). In real parameters k and y the physical " +
                "matrix is Mₜ(I+H+kK+yY), so the directions in the sandwiched matrix are Mₜ(K) and Mₜ(Y).",
                DescribeRole.Definition),
            Entry("physical-directional-hessian", "coldLogHessian", "Physical directional Hessian",
                "Qₜ(H,Y) is the second real derivative at y = 0 of y ↦ Fₜ(H+yY).",
                DescribeRole.Definition),
            Paragraph(Text("For r = 1/t in the cold range, Wu’s coefficient is α(r) = " +
                "3(r²−1)/(4(r²+r+1) log r). For Hermitian Y, Wₜ(Y) is " +
                "t³ ‖Y₀₀‖HS² + t ‖Y₀₁‖HS² + ‖Y₁₁‖HS², where the two crossing block norms agree. " +
                "The norms of the physical directions and center increment on the right of the bounds " +
                "are operator norms in occupation coordinates.")),
            Entry("cold-mixed-derivative-bound", "mixed_derivative_bound", "Mixed derivative with constant 784",
                "For every 0 < t ≤ 1/32, Hermitian occupation matrix H with ‖H‖ₒₚ ≤ 1/16, and arbitrary Hermitian " +
                "occupation matrices K and Y, write d for the real derivative at k = 0 of k ↦ Qₜ(H+kK,Y). " +
                "The theorem bounds α(1/t) |d| by 784 ‖K‖ₒₚ Wₜ(Y). Its proof establishes existence of d."),
            Entry("cold-hessian-variation", "hessian_variation", "Hessian variation from the cold base",
                "For every 0 < t ≤ 1/32 and Hermitian occupation matrices H and Y with ‖H‖ₒₚ ≤ 1/16, " +
                "α(1/t) |Qₜ(H,Y)−Qₜ(0,Y)| ≤ 784 ‖H‖ₒₚ Wₜ(Y). Apply the derivative bound along uH " +
                "for 0 ≤ u ≤ 1 with K = H."),
            Paragraph(Text("Near (k,y) = (0,0) the physical plane has the positive matrix floor (7t/8)I. " +
                "The real resolvent integral for the mixed derivative uses the weighted four-resolvent " +
                "bounds for the three ordered K,Y,Y words, each counted twice. For s ≥ 1, pairing the " +
                "degree-zero resolvent word with the cubic term gives an integrable s⁻² tail, as does the " +
                "positive-degree remainder. Multiplication by α(1/t) bounds the small-shift logarithm " +
                "uniformly in t.")))));

    private static DocumentBlock Entry(string id, string declaration, string title, string prose,
        DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Wu),
            Blocks(Paragraph(Text(prose))), role);
}
