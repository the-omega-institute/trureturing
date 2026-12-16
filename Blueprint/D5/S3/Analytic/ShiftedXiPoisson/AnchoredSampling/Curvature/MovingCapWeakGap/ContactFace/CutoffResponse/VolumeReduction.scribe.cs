using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse;

internal sealed class VolumeReductionDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/VolumeReduction";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "From the actual volume increment to a planar shell",
        H("From the actual volume increment to a planar shell"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cutoff-chart-compares-to-shifted-shell"),
                DeclarationHandle.Create(Module + ".cutoff_chart_compares_to_shifted_shell"),
                H("A two-cutoff volume comparison on a common depth chart"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Both strict disagreement events use the same attaining direction and the same depth chart scaled by d. On the compact depth support, feasibility is the condition q₁−q₂≤(x₂−x₁)/d.")),
                    Paragraph(Text("Integrate the two angular slice comparisons and subtract. The difference of the nested model sublevels is the half-open shell between b₁ and b₂. The error in the normalization by td³ is bounded by a fixed multiple of t²d² times the compact depth area."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/AngularSlice"))
        ]));
}
