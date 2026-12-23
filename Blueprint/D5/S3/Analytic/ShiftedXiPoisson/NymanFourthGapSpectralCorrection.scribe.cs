using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanFourthGapSpectralCorrectionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The first cutoff correction of the four-rate remainder at every nonnegative spectral argument.",
        H("First spectral correction of the fourth-gap remainder"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("fourth-gap-spectral-first-correction"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanFourthGapSpectralCorrection.fourthGap_spectral_first_correction"),
                H("Signed coefficient uniform in the spectral argument"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/guilleminsternberg2007riemann")),
                Blocks(
                    Paragraph(Text(
                        "Fix real face exponents α, β and γ. Let L(a,b) be the integral "
                        + "of exp(at+b(1−t)) on the unit segment. Let A be the exponential "
                        + "integral on the unit triangle, S = L(α,β) + L(β,γ) + L(γ,α), and "
                        + "D = L(α,β) + γA.")),
                    Paragraph(Text(
                        "For k ≥ 1, 0 ≤ r < 1 and s ≥ 0, multiply the order-k remainder "
                        + "for [r, exp(α/k), exp(β/k), exp(γ/k)] by (1−r)(1+s)/k². "
                        + "The result differs from A by the first correction "
                        + "[S/2 − rD/(1−r) − s(αA + L(β,γ))/(1+s)]/k "
                        + "and an error of at most C/[k²(1−r)²]. The constant C depends only on the exponents.")),
                    Paragraph(Text(
                        "Removing exp(α/k) in the exact recurrence separates the shifted "
                        + "three-rate remainder at order k+1. Its leading term follows from the "
                        + "two-rate divided difference and the geometric first moment. The formula "
                        + "when the two rates coincide supplies that case. The Taylor coefficient "
                        + "of exp(α/k) and the shifted three-rate term both multiply s/(1+s).")),
                    Paragraph(Text(
                        "The spatial correction is recovered at s = 0. On an interval of fourth "
                        + "rates bounded away from one, the remainder is bounded by a constant "
                        + "times k⁻². Fixed-tail and depth corrections are needed to identify "
                        + "the first correction of the integrated mass."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanFourthGapLatticeCorrection")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanFourthGapSpectralTransfer")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanTwoGapSplitting"))
        ]));
}
