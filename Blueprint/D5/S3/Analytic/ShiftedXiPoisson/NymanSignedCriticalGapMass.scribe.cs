using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanSignedCriticalGapMassDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The fourth-gap critical mass has a signed cutoff correction from the gap spectrum and the depth multiplicity.",
        H("Signed correction to the fourth-gap critical mass"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("critical-mass-signed-correction"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanSignedCriticalGapMass.critical_mass_signed_correction"),
                H("First correction at the paired critical radius"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix m and a > 0. The depth rates consist of two unit rates and m copies of a⁻¹. "
                        + "Let b have multiplicity d + 1 for d ≥ 0 and fix v with bv = 1. "
                        + "All remaining depth rates are below b. The N fixed squared gap rates are below v. "
                        + "The four moving squared rates at cutoff k are vr, v exp(α/k), v exp(β/k), "
                        + "and v exp(γ/k), with three fixed real exponents. Set n = N + 3. "
                        + "Write j = n + k + 1, where the gap vector has n + 1 coordinates, and let λ = k(1 − r). "
                        + "Multiply the mass by (1 − r) and divide by k² binomial(j + d, d). "
                        + "One constant bounds the signed error by C/λ² for all k ≥ 1 and 0 ≤ r < 1.")),
                    Paragraph(Text(
                        "Let A be the integral of exp(αx + βy + γ(1 − x − y)) on x,y ≥ 0, x + y ≤ 1. "
                        + "Write L(X,Y) for the integral of exp(Xt + Y(1 − t)) over 0 ≤ t ≤ 1. "
                        + "Set S = L(α,β) + L(β,γ) + L(γ,α), D = L(α,β) + γA, and H = αA + L(β,γ). "
                        + "Divide the depth and gap tails by b and v, respectively. The mass of each tail is "
                        + "the product of 1/(1 − t) and its count mean is the sum of t/(1 − t) over its entries t. "
                        + "Let μD and μG be these depth and gap means. The leading term A "
                        + "receives the gap correction [S/2 − rD/(1 − r) − (μG + 1/4)H]/k and the depth "
                        + "correction −A(μD + 3/4)d/(j + d). The leading term and both corrections share "
                        + "the two tail masses, the depth scale factor a⁻ᵐ bⁿ⁺¹, and the kernel mass 1/√b.")),
                    Paragraph(Text(
                        "At the common positive integration variable u, the depth and gap use spectral arguments "
                        + "u² and v/u². Their spectral fractions sum to one. With p = (1 + bu²)⁻¹, the kernel "
                        + "is p − p² and its product with the gap fraction is p² − p³. The profile moments give "
                        + "the averages 1/4 on the gap side and 3/4 on the depth side. The product remainder "
                        + "is bounded before integration. The cross term is of order 1/(kλ), which is bounded "
                        + "by 1/λ² since λ ≤ k. When d = 0, the depth deficit is uniformly geometric in j "
                        + "and the depth correction vanishes."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanUniformCriticalGapMass")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanFourthGapFixedTailCorrection")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanSignedDepthDeficit")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanUniformDepthDeficit")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanZeroDepthResolventCorrection"))
        ]));
}
