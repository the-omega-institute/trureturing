using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Zeros.GRH.Lib.Analytic.QuadraticTwist;

internal sealed class SquareResonanceTailDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Weighted square resonance tails", H("Square Resonance Tail"),
        Blocks(
            Describe.Lean(DescribeId.Create("square-resonance-rpow-tail"),
                DeclarationHandle.Create("D5/S3/Zeros/GRH/Lib/Analytic/QuadraticTwist/"
                    + "SquareResonanceTail.sum_squareResonance_rpow_tail_le"),
                H("Uniform tail bound for square resonances"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For 0 ≤ γ < 2σ − 1 there is a constant C > 0 depending only "
                        + "on σ and γ. For any real Y > 0 and finite set S of naturals at least Y, "
                        + "the sum of (nm)^(−σ) over ordered pairs in S × S for which nm or 2nm "
                        + "is a square is at most C Y^(−γ).")),
                    Paragraph(Text(
                        "Put τ = σ − γ/2. The two cutoffs give (nm)^(−γ/2) ≤ Y^(−γ). "
                        + "For k ∈ {1, 2}, when knm is a square, write kn = ℓ r² and m = ℓ s² "
                        + "using the squarefree part of kn. Each chosen triple determines "
                        + "the original pair for fixed k. Summing the resulting weights is bounded "
                        + "by k^τ times a product of three convergent series with exponent −2τ."))),
                DescribeRole.Theorem))));
}
