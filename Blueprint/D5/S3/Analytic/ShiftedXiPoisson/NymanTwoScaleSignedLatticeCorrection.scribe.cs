using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanTwoScaleSignedLatticeCorrectionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The five-rate lattice remainder at zero spectral argument has a signed bound that retains both scale factors.",
        H("Signed lattice correction at two independent scales"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("two-scale-signed-lattice-correction"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanTwoScaleSignedLatticeCorrection.twoScale_signed_lattice_correction"),
                H("Product-weighted remainder for five rates"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix the three face exponents α, β, γ. For k ≥ 1 and 0 ≤ λ, ρ ≤ k, "
                        + "use the order-k positive remainder P at zero spectral argument for "
                        + "[1−λ/k, exp(α/k), exp(β/k), exp(γ/k), 1−ρ/k]. "
                        + "On the coordinate four-simplex write the barycentric coordinates as h₁, h₂, x, y, z, with z omitted from the chart.")),
                    Paragraph(Text(
                        "Let A=αx+βy+γz−λh₁−ρh₂ and Q=(α²x+β²y+γ²z−A²)/2. "
                        + "Let I and L be the coordinate-volume integrals of exp(A) and exp(A)(10+Q). "
                        + "Let Z be the affine combination of the five rates using x, y, z for the exponential rates and h₁, h₂ for the linear rates. "
                        + "The cutoff normalization N is (k+1)(k+2)(k+3)(k+4)/k⁴.")),
                    Paragraph(Text(
                        "Write R=N Z^k−exp(A)(1+(10+Q)/k) and W=exp(−(λh₁+ρh₂)/2). "
                        + "One C ≥ 0 depending only on α, β, γ gives |R| ≤ C W/k² throughout the simplex. "
                        + "The absolute scalar error of P/k⁴ from I+L/k is at most the integral of |R|. "
                        + "This integral is bounded by (C/k²) times the integral of W, which is at most 16C/[k²(1+λ)(1+ρ)]. "
                        + "The estimate includes coincident rates and both the zero and unit endpoints of each linear rate.")),
                    Paragraph(Text(
                        "Hand calculations describe the domain limits. A positive cutoff makes the rate scaling and normalization well defined. "
                        + "At k=0 with zero scales and exponents, "
                        + "totalized division gives a scalar residual of magnitude 1/24 and a zero bound. "
                        + "The lower bounds on the scales give damping and positive denominator factors. "
                        + "For example, λ=−2, ρ=0, and k=1 give a negative denominator and a nonzero absolute integral at zero exponents. "
                        + "The upper bounds keep both linear rates nonnegative. With k=1, zero exponents and ρ=0, "
                        + "the order-one lattice remainder is 5−λ, while I+L tends to zero as λ tends to infinity "
                        + "by integrating the exponentially damped quadratic in λh₁. Thus no uniform bound of the given form survives removing the upper bound on λ. "
                        + "Exchanging the linear rates gives the same obstruction for ρ.")),
                    Paragraph(Text(
                        "The weighted mean of λ and ρ on the two slack coordinates gives the existing signed affine-power estimate at each point. "
                        + "Its damping is exp(−λh₁/2) exp(−ρh₂/2). The four-simplex lies in the coordinate unit box, "
                        + "whose product integral yields one inverse-linear factor for each slack coordinate."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanUniformFourthGap")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanUniformFourthGapSignedCorrection"))
        ]));
}
