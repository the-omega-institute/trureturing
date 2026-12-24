using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation;

internal sealed class ClippingRadiusDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/ClippingRadius";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Clipping on a disk surrounding the contact radius",
        H("Clipping on a disk surrounding the contact radius"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("actual-cutoff-clipping-with-radius-on-filter"),
                DeclarationHandle.Create(Module + ".actual_cutoff_clipping_with_radius_on_filter"),
                H("Clipping on a disk surrounding the contact radius"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The chart disk encloses both the depth support and the contact ellipse of radius √a. An omitted point lies in a strip whose radial and tangential scales are bounded by t² and t.")),
                    Paragraph(Text("The weighted mass of the omitted strip is bounded by Ct³. The normalized signed-chart volume differs from the uncut mass by at most Ct³+Jd²t²."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/ChartWindow")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/BandRate")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/ChartRates")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/VolumeReduction"))
        ]));
}
