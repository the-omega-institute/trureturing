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
                        "Fix the depth and gap parameters with critical relation bv = 1. "
                        + "The depth list has maximal rate b of multiplicity m₀ + 1, with m₀ ≥ 1. "
                        + "All other depth rates are below b and the fixed squared gap rates are below v. "
                        + "Write j = n + k + 1, where the gap vector has n + 1 coordinates, and let λ = k(1 − r). "
                        + "Multiply the mass by (1 − r) and divide by k² times the binomial weight at depth order j. "
                        + "One constant bounds the signed error by C/λ² for all k ≥ 1 and 0 ≤ r < 1.")),
                    Paragraph(Text(
                        "Use the triangle integral A, the sum S of its edge integrals, and the gap coefficients D and H. "
                        + "Let μG and μD be the geometric count means of the gap and depth tails. The leading term A "
                        + "receives the gap correction [S/2 − rD/(1 − r) − (μG + 1/4)H]/k and the depth "
                        + "correction −A(μD + 3/4)m₀/(j + m₀). The leading term and both corrections share "
                        + "the two tail masses, the depth scale factor a⁻ᵐ bⁿ⁺¹, and the kernel mass 1/√b.")),
                    Paragraph(Text(
                        "At the common positive integration variable u, the depth and gap use spectral arguments "
                        + "u² and v/u². Their spectral fractions sum to one. With p = (1 + bu²)⁻¹, the kernel "
                        + "is p − p² and its product with the gap fraction is p² − p³. The profile moments give "
                        + "the averages 1/4 on the gap side and 3/4 on the depth side. The product remainder "
                        + "is bounded before integration. The cross term is of order 1/(kλ), which is bounded "
                        + "by 1/λ² since λ ≤ k."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanUniformCriticalGapMass")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanFourthGapFixedTailCorrection")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanSignedDepthDeficit")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanZeroDepthResolventCorrection"))
        ]));
}
