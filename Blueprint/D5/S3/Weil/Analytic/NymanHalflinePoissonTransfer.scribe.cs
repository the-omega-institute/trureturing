using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Analytic;

internal sealed class NymanHalflinePoissonTransferDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "First-order energy of the continuously weighted Nyman residual",
        H("The half-line residual and shifted ξ energy"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weighted-nyman-halfline-first-order"),
                DeclarationHandle.Create(
                    "D5/S3/Weil/Analytic/NymanHalflinePoissonTransfer.weighted_nyman_halfline_first_order"),
                H("Uniform first-order coefficient"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Weil/baezduarte2002nyman"),
                    LibraryNoteRef.Create("D5/L/Analytic/burnol2003analyticestimate")),
                Blocks(
                    Paragraph(Text(
                        "Let A(ε,k) be the squared L² norm on the positive half-line of "
                        + "the actual synthesis x^(kε) Fε(x) plus the indicator of (0,1]. "
                        + "As ε decreases to zero, A(ε,k)/ε converges uniformly for "
                        + "0 ≤ k ≤ 1. Put λ = k/(1+k). The limit is "
                        + "(1+k)[4π(1−λ)S₁ − G(4λ(1−λ))]. Here S₁ weights each zero's "
                        + "multiplicity by the centered Cauchy density of scale 1/2 at its signed ordinate. "
                        + "G weights each single-zero deficit integral by that density at the same ordinate, "
                        + "with the multiplicity entering the deficit function.")),
                    Paragraph(
                        Ref("D5/S3/Weil/Analytic/NymanMellinArithmetic.arithmetic_residual_norm_sq"),
                        Text(" expresses the arithmetic norm in the measure dt/(2π). "
                            + "The completed amplitude enters that measure by using the Cauchy density "
                            + "1/[2π(t²+1/4)] and dividing the amplitude by 1/2+it. The bound in "),
                        Ref("D5/S3/Weil/Analytic/NymanCompletionFactorError.uniform_completion_factor_mellin_error"),
                        Text(" and contraction of the completed quotient bound the difference of their norms by Kε. "
                            + "The comparison uses 0 < ε ≤ 1/8. The frozen theorem "),
                        Ref("D5/S3/Zeros/GRH.riemannHypothesis"),
                        Text(" gives ζ(s₊) ≠ 0 at the right-shifted point s₊ = 1/2 + (1+k)ε + it. "),
                        Ref("D5/S3/Analytic/ShiftedXiPoisson/ActualXiHeightEnergy.shifted_xi_height_energy_first_order"),
                        Text(" gives the ξ Poisson coefficient at scale h = (1+k)ε, observation-height "
                            + "ratio λ = k/(1+k), and deficit depth 4λ(1−λ).")),
                    Paragraph(Text(
                        "The finite sharp-cutoff Mellin calculation at k = 0 is in Báez–Duarte, "
                        + "§2.2. Burnol, Theorem 4.1, gives the conditional Mellin transport "
                        + "at k = 1 with damping 2ε. The uniform energy comparison here covers the "
                        + "actual continuously weighted family in Appendix M of the English and "
                        + "Chinese editions of Quantum Geometry."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("halfline-poisson-gap-uniform-little-o"),
                DeclarationHandle.Create(
                    "D5/S3/Weil/Analytic/NymanHalflinePoissonTransfer.halfline_poisson_gap_uniform_little_o"),
                H("Uniform remainder for the energy difference"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let Bε be the shifted ξ scattering quotient. Write P(ε,k) for the integral "
                        + "of |1−Bε(t+ikε)|² against the centered Cauchy measure of scale 1/2. "
                        + "The normalized difference (A(ε,k)−P(ε,k))/(ε√ε) tends to zero "
                        + "uniformly for 0 ≤ k ≤ 1 as ε decreases to zero.")),
                    Paragraph(Text(
                        "Away from the countable zero ordinates, differentiability of ξ "
                        + "gives pointwise convergence of the completed residual divided by √ε, "
                        + "uniformly in k. The first-order Poisson upper bound controls its "
                        + "squared integral. The completion error divided by ε has a single "
                        + "square-integrable majorant. Splitting the cross term at a multiple "
                        + "of that majorant yields a dominated-convergence term and a tail "
                        + "bounded by the squared integral. The squared correction contributes "
                        + "a term of order √ε after normalization."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Weil/Analytic/NymanMellinArithmetic")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Weil/Analytic/NymanCompletionFactorError")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/ActualXiHeightEnergy")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Weil/ZeroData/UnconditionalCanonicalZeroData")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Zeros/GRH"))
        ]));
}
