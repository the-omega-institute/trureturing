using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse;

internal sealed class ChartWindowDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/ChartWindow";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Near-contact depth chart estimates",
        H("Near-contact depth chart estimates"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cutoff-chart-near-base"),
                DeclarationHandle.Create(Module + ".cutoff_chart_near_base"),
                H("Continuity and feasibility estimates on a bounded depth chart"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("On a bounded disk, the scaled samples remain in the local depth and rotation neighborhoods. This provides the positive depth and separation bounds and continuity of the shifted energy and weight in one eventual window."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("reference-face-growth-on-filter"),
                DeclarationHandle.Create(Module + ".reference_face_growth_on_filter"),
                H("Quadratic growth at a crossing of the actual face"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("As the parameters tend to contact, the location estimate places the face minimizer near the base. Local minimality and quadratic face growth then control the normalized energy whenever a bounded scaled depth lies on the actual face."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/ChartRates"))
        ]));
}
