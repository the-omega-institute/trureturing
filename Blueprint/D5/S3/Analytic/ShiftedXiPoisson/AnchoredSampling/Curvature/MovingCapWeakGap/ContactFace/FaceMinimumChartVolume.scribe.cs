using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace;

internal sealed class FaceMinimumChartVolumeDocument : IScribeDocumentDefinition
{
    private const string Root =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Full-chart disagreement at the face-minimum cutoff",
        H("Linear error for the full signed chart"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("face-minimum-chart-volume-rate"),
                DeclarationHandle.Create(Root + "ContactFace/FaceMinimumChartVolume.face_minimum_chart_volume_rate"),
                H("The volume normalized by td³ has error O(t+|w−k|)"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                          "Fix a radial root and a real cutoff parameter ℓ. Above the local contact "
                        + "curve W, write d = w−W(t) and e = t+|w−k|. At the unique interior minimum "
                        + "m of the fixed-reference face energy E, take the strict threshold "
                        + "Q+t²E(m)+t⁴d²ℓ. The full signed-chart disagreement volume divided by td³ "
                        + "differs from 32k a^(3/2)/(3G√H) by at most Ce. Here a = HD/(H+D). "
                        + "One parameter window and bound work for all attaining references at "
                        + "each fixed cutoff.")),
                    Paragraph(Text(
                          "Set b = E(m)/d²+t²ℓ and s = d√b. The face estimate makes b positive "
                        + "near contact and bounds |b−a| by a multiple of e. Both descriptions "
                        + "have the same strict cutoff and the optimizer boundary identifies the "
                        + "two local contact curves. Apply the centered finite-scale comparison at "
                        + "offset 1/√b and multiply by b^(3/2). The exact ellipse deficit below "
                        + "saturation contributes a multiple of max(0,b−a)^(3/2). The plateau "
                        + "term has linear error near a, and s is bounded by a multiple of e.")),
                    Paragraph(Text(
                          "The proof controls the first remainder in magnitude. Its coefficient "
                        + "and dependence on the path and cutoff require a higher-order comparison."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Root + "ContactFace/UpperFaceMinimum")),
            DocumentEdge.Dependency.Create(GidRef.Create(Root + "ContactBranchActiveRate")),
            DocumentEdge.Dependency.Create(GidRef.Create(Root + "ContactProfileEllipseDeficit"))
        ]));
}
