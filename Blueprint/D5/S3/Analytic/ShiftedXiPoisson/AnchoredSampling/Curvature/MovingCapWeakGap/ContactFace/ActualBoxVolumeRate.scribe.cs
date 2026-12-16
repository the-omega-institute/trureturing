using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace;

internal sealed class ActualBoxVolumeRateDocument : IScribeDocumentDefinition
{
    private const string Contact =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Quantitative volume comparison for feasible reflected boxes",
        H("Error on variable-width boxes"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("actual-localized-box-volume-bound"),
                DeclarationHandle.Create(Contact + "ActualBoxVolumeRate.actual_localized_box_volume_bound"),
                H("The normalized error is bounded by C/B + L e B^(3/2)"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                          "Fix a radial root and a real cutoff ℓ. Use the local contact curve W and "
                        + "write d = w−W(t) and e = t+|w−k|. For sufficiently small positive t and "
                        + "e with d > 0, all sufficiently large real widths B with eB < 1 are feasible "
                        + "around the unique interior fixed-reference face minimum. One parameter "
                        + "window works for every such width and every attaining reference.")),
                    Paragraph(Text(
                          "For the strict cutoff Q+t²E(m)+t⁴d²ℓ, let V be the disagreement volume "
                        + "on the image of the box in signed coordinates. Its ratio to t⁴d³B^(3/2) "
                        + "differs from 16k(2a)^(3/2)/(3G√(H+D)) by at most C/B + L e B^(3/2). "
                        + "The constants and the minimum width are allowed to depend on the cutoff.")),
                    Paragraph(Text(
                          "The two branch energy errors have one common bound of order eB². "
                        + "In each model threshold strip, coercivity confines the horizontal "
                        + "projection to a square of area of order B. The affine depth coordinate "
                        + "bounds the vertical fiber length by the energy tolerance divided by a. "
                        + "The two strips together contribute a volume error of order eB³ after division by t⁴d³. "
                        + "The model remainder contributes C/B after normalization. For B = e^(-2/5), "
                        + "the two terms give a normalized error of order e^(2/5)."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Contact + "ReflectedEnergyLimit")),
            DocumentEdge.Dependency.Create(GidRef.Create(Contact + "ReflectedBoxVolume")),
            DocumentEdge.Dependency.Create(GidRef.Create(Contact + "ReflectedGrowingBoxVolume"))
        ]));
}
