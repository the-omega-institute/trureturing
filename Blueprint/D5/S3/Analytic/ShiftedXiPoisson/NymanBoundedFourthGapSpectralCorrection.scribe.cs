using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanBoundedFourthGapSpectralCorrectionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "At bounded fourth-gap scale the spectral contribution combines the removed exponential rate and the surviving face.",
        H("Signed fourth-gap correction at all nonnegative spectral arguments"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("bounded-fourth-gap-spectral-signed-correction"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanBoundedFourthGapSpectralCorrection.fourthGap_bounded_spectral_signed_correction"),
                H("The bounded-scale spectral coefficient"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix real exponents α, β, γ and Λ ≥ 0. For k ≥ 1 and 0 ≤ λ ≤ min(Λ,k), "
                        + "use the four rates 1 − λ/k, exp(α/k), exp(β/k), exp(γ/k) at order k. "
                        + "Let I be the integral of exp(A) and L the integral of exp(A)(6 + B − A²/2), "
                        + "both in coordinate volume over the tetrahedron. With slack h, "
                        + "A = αx₁ + βx₂ + γx₃ − λh and B = (α²x₁ + β²x₂ + γ²x₃)/2.")),
                    Paragraph(Text(
                        "Write F for the coordinate-area integral of exp(βx + γy − λ(1−x−y)) "
                        + "over x,y ≥ 0, x+y ≤ 1. At every s ≥ 0 put q = s/(1+s). "
                        + "The positive remainder multiplied by (1+s)/k³ differs from "
                        + "I + (L − q(αI + F))/k by at most C/k². The constant depends only on "
                        + "the three exponents and Λ.")),
                    Paragraph(Text(
                        "The exact resolvent identity removes exp(α/k) and raises the order to k+1 "
                        + "while keeping all surviving rates at their original k. The affine power "
                        + "formula compares the normalized three-rate remainder at zero spectral argument "
                        + "to F. A second resolvent step bounds its spectral change through a two-rate "
                        + "remainder at order k+2. The factors 1 + q(exp(a/k) − 1) are bounded below "
                        + "by exp(−|a|), so both steps hold uniformly in s. The theorem supplies the "
                        + "gap factor before integration against any depth kernel."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanBoundedFourthGapCorrection")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanFourthGapSpectralCorrection")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanUniformFourthGap"))
        ]));
}
