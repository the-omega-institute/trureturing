using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanBoundedSignedCriticalGapMassDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The paired critical mass has a signed first correction with inverse-square error up to the unit fourth-gap rate.",
        H("Signed critical mass at bounded fourth-gap scale"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("critical-mass-bounded-signed-correction"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanBoundedSignedCriticalGapMass.critical_mass_bounded_signed_correction"),
                H("Uniform signed correction through the endpoint"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix natural numbers m, N and d, a positive depth parameter a, and rates b and v "
                        + "with bv = 1. The depth list consists of two unit rates and m copies of a⁻¹. "
                        + "It permutes to d + 1 copies of b and a fixed tail D strictly below b. "
                        + "Fix N gap coordinates q with q² < v, exponents α, β and γ, and a bound Λ ≥ 0. "
                        + "For each natural k ≥ 1 and 0 ≤ λ ≤ min(Λ,k), put r = 1 − λ/k. "
                        + "The four moving squared gap rates are vr, v exp(α/k), v exp(β/k) and v exp(γ/k).")),
                    Paragraph(Text(
                        "On the coordinate tetrahedron tᵢ ≥ 0, Σtᵢ ≤ 1, put "
                        + "A(t) = αt₀ + βt₁ + γt₂ − λ(1 − Σtᵢ) and "
                        + "Q(t) = (α²t₀ + β²t₁ + γ²t₂ − A(t)²)/2. "
                        + "Let I and L be the coordinate integrals of exp(A) and exp(A)(6 + Q). "
                        + "Let F be the coordinate integral of exp(βx + γy − λ(1 − x − y)) "
                        + "on x,y ≥ 0, x + y ≤ 1, and put H = αI + F.")),
                    Paragraph(Text(
                        "Divide the depth tail by b and the fixed squared gap rates by v. For each scaled "
                        + "tail, its mass is the product of (1 − t)⁻¹ and its count mean is the sum of "
                        + "t/(1 − t) over its entries t. Write M_D, M_G for the two masses and μ_D, μ_G for "
                        + "the two means. Set n = N + 3, j = n + k + 1 and w = d/(j + d). Divide the mass by "
                        + "k³ binomial(j + d, d). Its comparison value is "
                        + "I + (L − (μ_G + 1/4)H)/k − I(μ_D + 3/4)w, multiplied by "
                        + "b^(n + 1) M_D M_G/(a^m √b). One C ≥ 0 for the fixed data bounds the absolute "
                        + "difference by C/k² for every permitted k and λ.")),
                    Paragraph(Text(
                        "At each u > 0, the fixed-tail gap estimate and the signed depth estimate use "
                        + "the arguments v/u² and u², respectively. The bounded coefficients and the "
                        + "depth deficit give an inverse-square product error against the common kernel "
                        + "1/[(1 + bu²)(1 + v/u²)]. At bv = 1 the two spectral fractions sum to one. "
                        + "Their averages against this kernel are 1/4 on the gap side and 3/4 on the "
                        + "depth side. The kernel integral with the mass prefactor is 1/√b.")),
                    Paragraph(Text(
                        "At m = N = 0, a = b = v = 1, d = 1, empty tails and α = β = γ = λ = 0, "
                        + "the coordinate volumes give I = 1/6, L = 1 and H = 1/2. The comparison is "
                        + "1/6 + 7/(8k) − 1/[8(k + 5)], with first coefficient 3/4 in powers of 1/k. "
                        + "Whenever d = 0, the correction proportional to w vanishes."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanBoundedFourthGapFixedTailCorrection")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanBoundedFourthGapSpectralCorrection")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanSignedCriticalGapMass")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanUniformCriticalGapMass")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanUniformDepthDeficit"))
        ]));
}
