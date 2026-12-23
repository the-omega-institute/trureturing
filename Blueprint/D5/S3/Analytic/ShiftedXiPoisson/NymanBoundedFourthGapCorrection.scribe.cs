using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanBoundedFourthGapCorrectionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "At bounded fourth-gap scale, the zero-spectral lattice remainder has an explicit signed cutoff coefficient.",
        H("Signed fourth-gap lattice correction on bounded scales"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("bounded-fourth-gap-signed-correction"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanBoundedFourthGapCorrection.fourthGap_bounded_lattice_signed_correction"),
                H("First correction at bounded fourth-gap scale"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix three real exponents α, β, γ and a bound Λ ≥ 0. For k ≥ 1 and "
                        + "0 ≤ λ ≤ min(Λ,k), use the four rates 1 − λ/k, exp(α/k), exp(β/k), exp(γ/k) "
                        + "at cutoff order k and spectral argument zero. Divide the positive remainder by k³. "
                        + "On the coordinate tetrahedron use x₁, x₂, x₃ ≥ 0 with x₁+x₂+x₃ ≤ 1 "
                        + "and slack h = 1−x₁−x₂−x₃. Put A = αx₁ + βx₂ + γx₃ − λh "
                        + "and B = (α²x₁ + β²x₂ + γ²x₃)/2.")),
                    Paragraph(Text(
                        "The comparison is the integral of exp(A) plus 1/k times the integral of "
                        + "exp(A)(6 + B − A²/2), both in coordinate volume. One constant for the fixed "
                        + "exponents and Λ bounds the absolute error by C/k² throughout the stated range. "
                        + "The endpoint λ = 0 is included, as is λ = k whenever k ≤ Λ.")),
                    Paragraph(Text(
                        "The exact affine-power integral gives a prefactor (k+1)(k+2)(k+3). "
                        + "The weighted affine base agrees with exp(A/k + (B−A²/2)/k²) through the quadratic term. "
                        + "A cubic per-base bound gives a quadratic error after taking the k-th power. "
                        + "The prefactor contributes 6/k. The fourth rate is linear in 1/k at fixed λ "
                        + "and contributes the term −λh to A."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanUniformFourthGap"))
        ]));
}
