using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanFourthGapSpectralTransferDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The fourth-gap error estimate retains inverse decay in the spectral argument.",
        H("Fourth-gap spectral transfer"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("fourth-gap-uniform-spectral-error"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanFourthGapSpectralTransfer.fourthGap_uniform_spectral_error"),
                H("Weighted error at every nonnegative spectral argument"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix real face exponents α, β and γ. For positive integer k, 0 ≤ r ≤ 1 "
                        + "and real s ≥ 0, let λ = k(1 − r) and let R(s) be the order-k remainder "
                        + "at spectral argument s on the four rates r, exp(α/k), exp(β/k), exp(γ/k). "
                        + "Let A be the tetrahedral probability average with the three fixed "
                        + "exponents and fourth exponent −λ. A constant C ≥ 0 depending only on "
                        + "α, β and γ satisfies (1 + λ)|(1 + s)R(s)/k³ − A/6| ≤ C/k.")),
                    Paragraph(Text(
                        "Positive k keeps the cubic normalization and inverse cutoff defined. "
                        + "The interval for r gives nonnegative powers bounded by one. "
                        + "Nonnegative s gives positive spectral denominators and a "
                        + "nonnegative recurrence correction.")),
                    Paragraph(Text(
                        "Write x = exp(α/k) and let T be the remainder on the three rates obtained "
                        + "by deleting x. The recurrence gives (1 + sx)R(s) = R(0) − sT(k + 1, s), "
                        + "with 0 ≤ sT(k + 1, s) ≤ T(k, 0). The remaining list still contains r. "
                        + "The finite geometric sum therefore gives (1 + λ)T(k, 0) ≤ 6Mk² and "
                        + "(1 + λ)R(0) ≤ 12Mk³, where M = exp(max(|α|, |β|, |γ|)).")),
                    Paragraph(Text(
                        "The ratio (1 + s)/(1 + sx) lies between zero and exp(|α|). Its difference "
                        + "from one is bounded by exp(|α|)|1 − x|, which is at most "
                        + "|α| exp(2|α|)/k. The zero-argument lattice estimate supplies the "
                        + "remaining term. Dividing the conclusion by 1 + s gives the error "
                        + "bound C/(k(1 + λ)(1 + s)). Both endpoints of r are included. "
                        + "The statement concerns the four moving rates before adjoining "
                        + "fixed tail rates or integrating over depth."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanUniformFourthGap")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanFiniteGapMovingDepth")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanThreeGapSplitting")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanCriticalPairing")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanFiniteScaleTail"))
        ]));
}
