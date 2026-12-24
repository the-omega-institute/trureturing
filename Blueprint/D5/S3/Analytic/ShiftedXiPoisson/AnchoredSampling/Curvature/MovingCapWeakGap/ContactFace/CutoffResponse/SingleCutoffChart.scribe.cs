using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse;

internal sealed class SingleCutoffChartDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SingleCutoffChart";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Weighted clipping in a single depth sublevel",
        H("Weighted clipping in a single depth sublevel"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("actual-cutoff-clipping-on-filter"),
                DeclarationHandle.Create(Module + ".actual_cutoff_clipping_on_filter"),
                H("Clipping and slice errors in the scaled depth chart"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Use the same attaining reference and face coordinate in the shifted energy and the cutoff. The cutoff lies at most Lt² above the face value after division by d². The elliptic disk and both error constants are uniform along the filter.")),
                    Paragraph(Text("An exterior sublevel point crosses the feasibility line at positive radius. The radial derivative bounds the distance beyond the crossing by O(t²). Quadratic growth at the face bounds the displacement along the line by O(t). Fubini bounds the weighted mass of the resulting strip by Ct³.")),
                    Paragraph(Text("The exact signed volume divided by td³ differs from the integral over the uncut shifted sublevel by at most Ct³+Jd²t². The second term is the angular slice error on the feasible chart."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/ClippingRadius")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/ChartWindow")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/BandRate")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/ChartRates")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FixedReference")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/VolumeReduction"))
        ]));
}
