using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation;

internal sealed class ReferenceChartDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/ReferenceChart";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cutoff comparison for attaining references",
        H("Cutoff comparison for attaining references"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("actual-cutoff-data-on-filter"),
                DeclarationHandle.Create(Module + ".actual_cutoff_data_on_filter"),
                H("Cutoff comparison for attaining references"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Along a filter approaching contact, choose a bounded cutoff, any attaining reference and the unique minimizer on the specified closed face interval at each parameter. The minimizer lies in its interior. The face position, the normalized cutoff level and the defining gradient satisfy uniform estimates.")),
                    Paragraph(Text("The canonical reference direction agrees with the attaining direction up to sign. The signed gates therefore have the same volume. The chart comparison uses a disk with radius greater than the contact radius and bounds the weighted loss and the slice error."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/ClippingRadius")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FixedReference")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/ChartWindow"))
        ]));
}
