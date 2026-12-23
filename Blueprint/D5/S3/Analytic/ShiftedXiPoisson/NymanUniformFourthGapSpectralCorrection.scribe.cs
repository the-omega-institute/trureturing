using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanUniformFourthGapSpectralCorrectionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The signed correction retains the fourth-gap scale weight for every nonnegative spectral argument.",
        H("Uniform signed fourth-gap spectral correction"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("uniform-fourth-gap-spectral-correction"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanUniformFourthGapSpectralCorrection.fourthGap_uniform_spectral_signed_correction"),
                H("Weighted signed spectral expansion"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix real exponents α, β, γ. For natural k ≥ 1, real 0 ≤ λ ≤ k and s ≥ 0, "
                        + "let Pₖ(s) be the order-k positive remainder of the rates "
                        + "1 − λ/k, exp(α/k), exp(β/k), exp(γ/k). Put q = s/(1+s).")),
                    Paragraph(Text(
                        "On the coordinate tetrahedron put h = 1−x−y−z, "
                        + "A = αx + βy + γz − λh and B = (α²x + β²y + γ²z)/2. "
                        + "Let I and L be the coordinate integrals of exp(A) and exp(A)(6 + B − A²/2). "
                        + "Let F be the coordinate triangle integral of exp(βx + γy − λ(1−x−y)). "
                        + "One C ≥ 0 depending only on the exponents bounds the absolute error of "
                        + "(1+s)Pₖ(s)/k³ from I + (L − q(αI + F))/k by C/[k²(1+λ)].")),
                    Paragraph(Text(
                        "Removing the α rate by the resolvent identity raises the remainder order to k+1. "
                        + "The exact triangle integral at zero argument retains the original cutoff k. "
                        + "The extra power multiplies the affine base once, and its discrepancy from one "
                        + "is bounded by a constant times (1 + λh)/k. "
                        + "The pointwise exponential decay absorbs this factor before triangle integration. "
                        + "A second resolvent identity uses the weighted geometric bound at order k+2. "
                        + "The front factor contributes αI, and both shifted orders preserve the rates.")),
                    Paragraph(Text(
                        "The result includes λ = 0 and λ = k, and applies to the four-rate remainder "
                        + "before the depth integral."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanBoundedFourthGapSpectralCorrection")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanUniformFourthGapSignedCorrection")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanSimplexEndpointRate")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanFourthGapSpectralTransfer"))
        ]));
}
