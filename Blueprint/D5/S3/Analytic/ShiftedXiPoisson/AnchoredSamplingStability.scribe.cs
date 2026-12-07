using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class AnchoredSamplingStabilityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingStability";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Stability of shrinking anchored Nyman samples",
        H("The highest profile coefficient determines the limiting inverse"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("anchored-nyman-scaled-inverse"),
                DeclarationHandle.Create(Module + ".scaled_inverse_tendsto"),
                H("Limit of the scaled inverse"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix a known multiplicity bound M of at least two and M − 1 distinct "
                        + "positive relative depths zᵢ in (0, 1]. Sample the original coefficient "
                        + "at zero and at parameters whose depths are t zᵢ. For the original "
                        + "real weights, the sampling operator is a square matrix L(t).")),
                    Paragraph(Text(
                        "For profile coefficients fⱼ and moments Iⱼ = ∫ (1 + u²)⁻ʲ du, "
                        + "interpolate ∑ⱼ Iⱼ tʲ fⱼ Xʲ⁻¹ at the fixed nodes zero and zᵢ. "
                        + "The original readings a give the value t a₀/4 "
                        + "at zero and (a₀ − aᵢ)/((1 + kᵢ) zᵢ) at zᵢ. Reconstruction of "
                        + "the weights from these coefficients, multiplied by tᴹ, extends continuously "
                        + "to t = 0. This extension equals tᴹ L(t)⁻¹ for 0 < t ≤ 1."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("anchored-nyman-limit-rank"),
                DeclarationHandle.Create(Module + ".limitingMatrix_rank"),
                H("One-dimensional limiting image"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Only the highest profile coefficient survives in the scaled inverse. "
                        + "Its interpolation functional has coefficient −βᵢ at the positive "
                        + "reading aᵢ, with βᵢ = 1/(zᵢ² ∏ⱼ≠ᵢ (zᵢ − zⱼ)). The product ranges "
                        + "over the other positive nodes. The anchor coefficient "
                        + "is the sum of the βᵢ. The output vector comes from the negative "
                        + "positive-degree coefficients of (1 − X)ᴹ divided by the moment "
                        + "of order M. Its last coordinate is nonzero. "
                        + "Distinct positive nodes make every βᵢ nonzero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("anchored-nyman-amplification"),
                DeclarationHandle.Create(Module + ".inverse_norm_tendsto"),
                H("Positive leading constant for maximum-norm errors"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Equip the reading and weight spaces with their maximum norms. The "
                        + "induced matrix norm is the maximum absolute row sum. Multiplying "
                        + "the inverse norm by tᴹ gives a finite positive limit equal to "
                        + "the norm of the explicit limiting matrix. The binomial coefficient "
                        + "binom(M, floor(M/2)) divided by the moment of order M multiplies "
                        + "the absolute row sum |∑ᵢ βᵢ| + ∑ᵢ |βᵢ|. Its first term comes from "
                        + "the anchor reading and its second term comes from the positive readings.")),
                    Paragraph(Text(
                        "The result holds for a fixed finite support bound and fixed relative "
                        + "depths with arbitrary signed reading errors."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("anchored-nyman-uniform-polynomial-bound"),
                DeclarationHandle.Create(Module + ".eventually_lower_of_bounded_polynomial"),
                H("A lower bound independent of the choice of depths"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let P have degree at most M, zero linear coefficient, and magnitude "
                        + "at most one on the unit interval. Near scale zero, every admissible "
                        + "design has scaled amplification at least binom(M, floor(M/2)) "
                        + "times the absolute degree-M coefficient of P divided by the moment "
                        + "of order M, up to any prescribed positive error.")),
                    Paragraph(Text(
                        "Set the anchor reading to P(0). Choose the positive readings so that "
                        + "interpolation recovers (P(0) − P(X))/X + t P(0)/4 on every design. "
                        + "The reading norm is at most 1 + 3t. The central recovered weight, "
                        + "multiplied by tᴹ, is continuous in the scale and independent of the depths. At "
                        + "scale zero its magnitude is the claimed coefficient bound."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("three-anchored-finite-norm"),
                DeclarationHandle.Create(Module + ".three_anchored_inverse_norm"),
                H("Exact noise amplification for three anchored samples"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let the depths be 0, tx, and ty with 0 < t ≤ 1 and 0 < x < y ≤ 1. For weights on"
                        + " multiplicities one through three, multiply the induced maximum norm of the inverse"
                        + " by πt³. The result is the sum of (8 − 2ty)(1 + √(1 − tx)) divided by x²(y − x) and"
                        + " (−2t + t²(x + y)/2) divided by xy.")),
                    Paragraph(Text(
                        "Interpolate the normalized readout by a quadratic and use the second and third"
                        + " Cauchy moments π/2 and 3π/8 to recover the original weights. The absolute row sum"
                        + " for the weight of multiplicity two achieves the matrix norm. The alternating"
                        + " signed original readings attain that row sum."))),
                DescribeRole.Theorem)),
        []));
}
