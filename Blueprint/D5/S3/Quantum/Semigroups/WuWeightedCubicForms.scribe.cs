using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Semigroups;

internal sealed class WuWeightedCubicFormsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Semigroups/WuWeightedCubicForms.";
    private static readonly LibraryNoteRef Wu = LibraryNoteRef.Create("D5/L/SpinModels/wu2026sharp");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Weighted cubic trace forms and directional estimates for a cold CAR mode.",
        H("Weighted cubic forms for a cold CAR mode and a tracial spectator"),
        Blocks(
            Paragraph(Text("In the exponent-three setting of Wu’s equation (3.54), write R = exp(β/3) " +
                "and t = 1/R. Group the occupation basis by cold index and write X = [[A,B],[L,C]]. " +
                "The relative sandwich is N = √S X √S with S = diag(tI,I). All traces are ordinary " +
                "matrix traces. <https://arxiv.org/html/2610.33686v1#S3.E54>")),
            Describe.Lean(DescribeId.Create("directed-overlaps"), DeclarationHandle.Create(Owner + "directed_overlaps"),
                H("Directed CAR trace overlaps"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Wu),
                Blocks(
                    Paragraph(Text("For t > 0 and every complex X, the cold lowering jump is " +
                        "J = [[0,Z],[0,0]] with Z = diag(1,−1) on the spectator. Write γ = 9/[4(1+R³)] " +
                        "and g₀ = 9/[4(1+t³)]. The forward overlap γR² Re Tr(N² J N J*) equals " +
                        "g₀[t³ Re Tr(A² Z C Z) + t² Re Tr(B L Z C Z)]. The backward overlap " +
                        "γR Re Tr(N² J* N J) equals g₀[t³ Re Tr(C² Z A Z) + t⁴ Re Tr(L B Z A Z)]. " +
                        "The products B L and L B retain the order in which each jump visits the cold blocks."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cubic-centered-difference"),
                DeclarationHandle.Create(Owner + "cubic_centered_difference"),
                H("Exact centered second difference"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Wu),
                Blocks(
                    Paragraph(Text("For real t, c₀, q and s, write P for the cubic with parameters t, c₀ " +
                        "and q. For all complex matrices X and Y, the difference P(X+sY) + P(X−sY) − 2P(X) " +
                        "equals 2s² times the quadratic coefficient of the polynomial u ↦ P(X+uY). " +
                        "The coefficient sums the three ways to put Y into two slots of the trace form " +
                        "and X into the remaining slot."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cubic-directional-quadratic-variation"),
                DeclarationHandle.Create(Owner + "cubic_directional_quadratic_variation"),
                H("Weighted variation between two centers"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Wu),
                Blocks(
                    Paragraph(Text("For 0 ≤ t ≤ 1, |c₀| ≤ 3, |q| ≤ 3 and complex matrices X, H and Y, " +
                        "the absolute change in twice the quadratic coefficient in direction Y between " +
                        "centers X and X+H is at most 2000 ‖H‖ₒₚ Wₜ(Y). The weight Wₜ(Y) is " +
                        "t³ ‖Y₀₀‖HS² + t max(‖Y₀₁‖HS², ‖Y₁₀‖HS²) + ‖Y₁₁‖HS², where ‖·‖HS " +
                        "is the Hilbert–Schmidt norm.")),
                    Paragraph(Text("In a closed cubic cycle, the sandwich gives one power of t for " +
                        "each visit to cold index 0. These powers bound the product of the two marked " +
                        "direction blocks. The directed cold overlaps use their explicit powers of t."))),
                DescribeRole.Theorem))));
}
