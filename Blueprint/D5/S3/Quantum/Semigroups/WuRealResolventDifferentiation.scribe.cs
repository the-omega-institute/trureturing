using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Semigroups;

internal sealed class WuRealResolventDifferentiationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Semigroups/WuRealResolventDifferentiation.";
    private static readonly LibraryNoteRef Wu = LibraryNoteRef.Create("D5/L/SpinModels/wu2026sharp");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Ordered mixed differentiation of the real resolvent kernel and cubic CFC trace logarithm.",
        H("Mixed differentiation of the cubic trace logarithm"),
        Blocks(
            Paragraph(Text("In the exponent-three setting of Wu v1, Remark 3.15, equation (3.54), use " +
                "the ordinary trace of finite complex matrices and real parameters k and y. Write " +
                "B(k,y) = A+kK+yY and use the combined kernel Q(B,s) = (1+s)⁻¹ B³ − B³(B+sI)⁻¹. " +
                "<https://arxiv.org/html/2610.33686v1#S3.E54>")),
            Entry("ordered-mixed-words", "orderedThird", "Three ordered resolvent words",
                "For R = (A+sI)⁻¹, let W(R,K,Y) be R K R Y R Y R + R Y R K R Y R + " +
                "R Y R Y R K R. Each placement of K occurs twice in the mixed derivative " +
                "because the two Y insertions can be labeled in either order.", DescribeRole.Definition),
            Entry("mixed-kernel-matrix", "thirdMatrix", "Combined mixed derivative matrix",
                "The combined matrix T(A,K,Y,s) is 2(1+s)⁻¹(Y²K + YKY + KY²) − 2s³ W(R,K,Y). " +
                "The first term differentiates the cubic polynomial and the second differentiates the inverse.",
                DescribeRole.Definition),
            Entry("pointwise-mixed-derivative", "hasDerivAt_kernel_mixed", "Pointwise mixed derivative",
                "For any finite matrix index type with decidable equality, arbitrary complex matrices A, K and Y, " +
                "and real s with A+sI invertible, take the second actual derivative in y at zero of " +
                "Re Tr Q(B(k,y),s). The resulting function of k is differentiable at zero with derivative " +
                "Re Tr T(A,K,Y,s)."),
            Entry("integrated-mixed-derivative", "hasDerivAt_cubic_trace_log_mixed",
                "Mixed derivative of the cubic CFC trace logarithm",
                "For complex n × n matrices indexed by Fin n, fix c > 0 and assume B(k,y) ≥ cI in the " +
                "matrix order throughout a neighborhood of (0,0), with the same c for both parameters. " +
                "Then Re Tr T(A,K,Y,s) is integrable on (0,∞). Take the second actual derivative in y at " +
                "zero of Re Tr(3 B(k,y)³ log B(k,y)), where log is the continuous functional calculus of the " +
                "real logarithm. The resulting function of k is differentiable at zero with derivative " +
                "3 ∫₀∞ Re Tr T(A,K,Y,s) ds. The proof uses the ordinary Lebesgue integral in s."),
            Paragraph(Text("To differentiate under the integral, factor the kernel and each of the three " +
                "successive derivatives by [(1+s)(c+s)]⁻¹. The normalized resolvent (c+s)(B+sI)⁻¹ has " +
                "operator norm at most one for s ≥ 0 on this neighborhood. Local boundedness of B and " +
                "finite-dimensional compactness bound the remaining factors, giving an integrable " +
                "majorant proportional to (1+c)/(c+s)².")),
            Paragraph(Text("For one cold signed CAR mode and one tracial spectator, group the occupation " +
                "basis by cold index and set t = exp(−β/3) with finite β ≥ 0. Put S = diag(tI,I) and " +
                "Mₜ(X) = √S X √S. The physical cold base is A = Mₜ(I) = S, with directions Mₜ(K) and " +
                "Mₜ(Y) for occupation matrices K and Y. For Hermitian directions, A(k,y) = Mₜ(I+kK+yY) " +
                "satisfies A(k,y) ≥ (t/2)I whenever ‖A(k,y)−S‖ₒₚ < t/2, since S ≥ tI. " +
                "The integrated theorem uses Fin n indices, so its application " +
                "to A(k,y) uses a relabeling of the four occupation states by Fin 4.")),
            Entry("cold-base-small-shift", "norm_trace_orderedThird_cold_small", "Cold-base small-shift estimate",
                "For 0 < t ≤ 1 and 0 ≤ s ≤ 1, let R = (S+sI)⁻¹. For arbitrary complex occupation matrices " +
                "K and Y, s³ times the complex modulus of Tr W(R,Mₜ(K),Mₜ(Y)) is at most " +
                "48 Wₜ(Y) ‖K‖ₒₚ/(s+t). The weight Wₜ(Y) is t³ ‖Y₀₀‖HS² + " +
                "t max(‖Y₀₁‖HS², ‖Y₁₀‖HS²) + ‖Y₁₁‖HS², with Hilbert–Schmidt norms on the cold blocks " +
                "and the operator norm of the original K. The three placements use the weighted " +
                "resolvent-word bound with the two Y slots marked."),
            Paragraph(Text("The resolvent term in T has coefficient −2s³, so the absolute value of its " +
                "real trace is at most 96 Wₜ(Y) ‖K‖ₒₚ/(s+t) at the cold base for 0 ≤ s ≤ 1. " +
                "The subsequent temperature-uniform Hessian-variation estimate uses the " +
                "integrated mixed derivative along perturbed physical bases. It requires weighted " +
                "small-shift bounds along that path and large-shift bounds for the paired cubic and " +
                "resolvent terms.")))));

    private static DocumentBlock Entry(string id, string declaration, string title, string prose,
        DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Wu),
            Blocks(Paragraph(Text(prose))), role);
}
