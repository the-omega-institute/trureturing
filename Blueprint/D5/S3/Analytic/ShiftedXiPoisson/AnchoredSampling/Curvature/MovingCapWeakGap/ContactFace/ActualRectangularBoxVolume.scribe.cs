using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace;

internal sealed class ActualRectangularBoxVolumeDocument : IScribeDocumentDefinition
{
    private const string Contact =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Quantitative disagreement volume on reflected rectangles",
        H("Horizontal square-root widths"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("actual-rectangular-volume-bound"),
                DeclarationHandle.Create(Contact + "ActualRectangularBoxVolume.actual_rectangular_volume_bound"),
                H("The normalized rectangular error is bounded by C/B + L eB"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                          "Use the same radial-root parameters, contact curve, fixed-reference face "
                        + "energy and strict signed gates as in the quantitative box comparison. "
                        + "The cap constraint is attained at a common depth pair. The upper depth "
                        + "equals 1 exactly when w≤W(t) near the contact point. Write d=w−W(t) and "
                        + "e=t+|w−k|. Fix a real cutoff parameter ℓ. In one window 0<t<δ, "
                        + "|w−k|<δ and d>0, choose B≥B₀≥1 with eB<1 and any attaining reference.")),
                    Paragraph(Text(
                          "Center the sampling map at the unique interior minimum m of the "
                        + "reference-face energy on [k−R,k+R]. For a cutoff-dependent R₀>0, "
                        + "restrict the disagreement at Q+t²E(m)+t⁴d²ℓ to the sampling image "
                        + "of |u|,|b|≤R₀√B and 0≤v≤B. On that image the sample depths satisfy "
                        + "0<z₁<z₂≤1 and the signed angle satisfies |tβ|<1. Its volume divided "
                        + "by t⁴d³B^(3/2) differs from 16k(2a)^(3/2)/(3G√(H+D)) by at most "
                        + "C/B+LeB. The same constants and window work for all attaining "
                        + "references and qualifying widths at each fixed cutoff.")),
                    Paragraph(Text(
                          "The shared energy bound uses horizontal half width h between 1 and B. "
                        + "The mixed depth term and the two reflected angular errors contribute "
                        + "at most a constant times eBh. Setting h=R₀√B gives tolerance "
                        + "O(eB^(3/2)). Coercivity makes the rectangle large enough to contain "
                        + "both clipped model sublevels. The combined vertical threshold strips "
                        + "have mass O(B) times the tolerance. Division by B^(3/2) leaves O(eB) "
                        + "alongside the model remainder O(1/B). The width B=e^(-1/2) gives "
                        + "normalized error O(√e). This coefficient measures the restricted part "
                        + "of the chart."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Contact + "ActualBoxVolumeRate")),
            DocumentEdge.Dependency.Create(GidRef.Create(Contact + "ReflectedBoxVolume")),
            DocumentEdge.Dependency.Create(GidRef.Create(Contact + "ReflectedGrowingBoxVolume"))
        ]));
}
