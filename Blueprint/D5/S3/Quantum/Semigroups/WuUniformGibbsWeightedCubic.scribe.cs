using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Semigroups;

internal sealed class WuUniformGibbsWeightedCubicDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Semigroups/WuUniformGibbsWeightedCubic.";
    private static readonly LibraryNoteRef Wu = LibraryNoteRef.Create("D5/L/SpinModels/wu2026sharp");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A temperature-uniform weighted bound for the cubic part of the cold CAR deficit.",
        H("Weighted cubic variation near the cold Gibbs center"),
        Blocks(
            Paragraph(Text("Take exponent three in Wu’s equation (3.54) with one cold CAR mode and one " +
                "tracial spectator. Write R = exp(β/3) and t = 1/R. Group the occupation basis by the cold index, " +
                "with two spectator indices inside each block. For X = [[A,B],[L,C]], put " +
                "S = diag(tI,I) and N = √S X √S. All traces are ordinary matrix traces. " +
                "<https://arxiv.org/html/2610.33686v1#S3.E54>")),
            Describe.Lean(DescribeId.Create("operator-deficit-relative-root"),
                DeclarationHandle.Create(Owner + "operatorDeficit_relativeRoot"),
                H("The cubic part of the operator deficit"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Wu),
                Blocks(
                    Paragraph(Text("For t > 0 and every complex X, set T = Re Tr(N³), " +
                        "P₀ = diag(I,0), and p = Re Tr(P₀ N³). The exponent-three operator deficit " +
                        "evaluated at the relative root N is Pₜ(X) − α Re Tr(N³ log(N³)) + α T log(T/2), " +
                        "where α is Wu’s cubic coefficient at R and the matrix logarithm uses real " +
                        "continuous functional calculus.")),
                    Paragraph(Text("The cubic Pₜ(X) consists of the tracial spectator energy, the mass terms " +
                        "c₀ T + q p, and the negatives of the two directed cold overlaps. The coefficients " +
                        "are c₀ = γ − α log(1+t³) and q = γ(R³−1) + 3α log t. With " +
                        "Jₛ = diag(e,e), where e = |0⟩⟨1| acts on the spectator, the tracial energy is " +
                        "(9/8)[T − Re Tr(N² Jₛ N Jₛ*) − Re Tr(N² Jₛ* N Jₛ)]."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("physical-cubic-variation"),
                DeclarationHandle.Create(Owner + "physical_cubic_variation"),
                H("Uniform bound for the quadratic directional variation"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Wu),
                Blocks(
                    Paragraph(Text("For 0 < t ≤ 1/32 and arbitrary complex matrices H and Y, the absolute " +
                        "change in twice the coefficient of s² in Pₜ(X+sY), as the center X moves from I to I+H, " +
                        "is at most 2000 ‖H‖ₒₚ Wₜ(Y). Writing ‖·‖HS for the Hilbert–Schmidt norm, the weight is " +
                        "Wₜ(Y) = t³ ‖Y₀₀‖HS² + t max(‖Y₀₁‖HS², ‖Y₁₀‖HS²) + ‖Y₁₁‖HS². " +
                        "For Hermitian Y the two crossing norms agree.")),
                    Paragraph(Text("The quadratic coefficient inserts Y in two of the three slots of the " +
                        "trace products and the center in the third. Each closed cubic cycle carries " +
                        "one factor of t per visit to cold index 0, enough to supply the weights of " +
                        "both Y blocks. The four directed cold terms supply those weights through their " +
                        "explicit powers of t. The physical coefficients satisfy |c₀|, |q| ≤ 3 throughout " +
                        "this temperature range."))),
                DescribeRole.Theorem),
            Paragraph(Text("The uniform Gibbs neighborhood argument takes X positive definite with " +
                "‖c⁻¹X−I‖ₒₚ ≤ 10⁻⁷ for some c > 0. Homogeneity permits c = 1. The direction from the " +
                "spectator occupation pinching of X to X has zero spectator diagonal in every cold block. " +
                "The cubic variation " +
                "bound controls the polynomial contribution along this segment with a constant independent " +
                "of R. The neighborhood comparison also uses positivity of the transverse second variation " +
                "at I, separate variation estimates for the two logarithmic terms, and the inequality on " +
                "pinched observables.")))));
}
