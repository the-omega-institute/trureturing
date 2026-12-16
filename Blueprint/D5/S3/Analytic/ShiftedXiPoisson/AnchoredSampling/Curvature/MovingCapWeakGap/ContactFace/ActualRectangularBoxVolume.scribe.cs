using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace;

internal sealed class ActualRectangularBoxVolumeDocument : IScribeDocumentDefinition
{
    private const string Contact =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Localization and volume of disagreement in reflected boxes",
        H("Horizontal square-root widths"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("actual-rectangular-volume-bound"),
                DeclarationHandle.Create(Contact + "ActualRectangularBoxVolume.actual_rectangular_volume_bound"),
                H("Rectangular localization gives normalized box error at most C/B + L eB"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                          "Use the same radial-root parameters, contact curve, fixed-reference face "
                        + "energy and strict signed gates as in the quantitative box comparison. "
                        + "All minimizers of the constrained Hessian share a depth pair. The upper depth "
                        + "equals 1 exactly when w≤W(t) near the contact point. Write d=w−W(t) and "
                        + "e=t+|w−k|. One window 0<t<δ, |w−k|<δ and d>0 works for every "
                        + "real cutoff parameter ℓ. For each ℓ choose B≥B₀≥1 with eB<1 "
                        + "and any attaining reference.")),
                    Paragraph(Text(
                          "Center the sampling map at the unique interior minimum m of the "
                        + "reference-face energy on [k−R,k+R]. Throughout the box |u|,|b|≤B, "
                        + "0≤v≤B the restored depths lie in the depth triangle and the signed "
                        + "sample coordinate β satisfies |tβ|<1. At the strict cutoff "
                        + "Q+t²E(m)+t⁴d²ℓ, the restriction of each actual gate to the sampling "
                        + "image of this box equals its restriction to the sampling image of "
                        + "|u|,|b|≤R₀√B, 0≤v≤B. The disagreement has the same restriction "
                        + "identity. Its volume divided "
                        + "by t⁴d³B^(3/2) differs from 16k(2a)^(3/2)/(3G√(H+D)) by at most "
                        + "C/B+LeB. The same constants and window work for all attaining "
                        + "references and qualifying widths at each fixed cutoff.")),
                    Paragraph(Text(
                          "The shared energy bound uses horizontal half width h between 1 and B "
                        + "and tolerance K eBh with the same face minimizer. At h=B the actual "
                        + "sublevels in the box lie in model sublevels at cutoff ℓ+KB. Quadratic "
                        + "coercivity confines both model sublevels to the rectangle for every "
                        + "level at most ℓ+KB. The comparison there uses h=R₀√B, with "
                        + "tolerance O(eB^(3/2)). The threshold strips have mass O(B) times the "
                        + "tolerance. Division by B^(3/2) leaves O(eB) alongside the model "
                        + "remainder O(1/B). The width B=e^(-1/2) gives normalized error O(√e). "
                        + "The volume is restricted to the sampling image of the box."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Contact + "ActualBoxVolumeRate")),
            DocumentEdge.Dependency.Create(GidRef.Create(Contact + "ReflectedBoxVolume")),
            DocumentEdge.Dependency.Create(GidRef.Create(Contact + "ReflectedGrowingBoxVolume"))
        ]));
}
