using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanBoundedFourthGapFixedTailCorrectionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Each fixed subcritical tail contributes its geometric mass and its first moment to the signed expansion.",
        H("Fixed-tail correction at bounded fourth-gap scale"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("bounded-fourth-gap-fixed-tail-signed-correction"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanBoundedFourthGapFixedTailCorrection.fourthGap_bounded_fixed_tail_signed_correction"),
                H("Signed correction with a fixed tail and a shifted cutoff"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix real exponents α, β, γ, a bound Λ ≥ 0, and a finite list T of rates in [0,1). "
                        + "Take k ≥ 1, 0 ≤ i ≤ k, 0 ≤ λ ≤ min(Λ,k), and s ≥ 0. "
                        + "Use T followed by 1 − λ/k, exp(α/k), exp(β/k), and exp(γ/k) at order k−i. "
                        + "Keep the original k in the rates and in the normalizing factor (1+s)/k³.")),
                    Paragraph(Text(
                        "Use the coordinate integrals I, L, F of the bounded spectral estimate and write "
                        + "H = αI + F and q = s/(1+s). The tail has mass M = ∏(1−t)⁻¹ and moment "
                        + "μ = ∑ t/(1−t). The normalized remainder differs from "
                        + "M[I + (L−(q+i+μ)H)/k] by at most C(1+i)²/k². "
                        + "One constant for the fixed exponents, Λ and T works throughout the range.")),
                    Paragraph(Text(
                        "The second order difference of the unnormalized spectral remainder is bounded "
                        + "by a constant times k, uniformly over the intermediate orders and spectral arguments. "
                        + "The expansions at s=0 and s=1 then fix the first order difference. "
                        + "Backward summation and the finite geometric recursion yield the shift i+μ. "
                        + "The bound includes λ=0, and the list T stays fixed."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanBoundedFourthGapSpectralCorrection")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanFourthGapFixedTailCorrection"))
        ]));
}
