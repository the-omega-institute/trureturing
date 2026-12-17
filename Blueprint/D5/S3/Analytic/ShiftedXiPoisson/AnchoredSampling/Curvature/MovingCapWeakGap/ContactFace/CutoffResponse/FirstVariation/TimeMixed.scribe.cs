using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation;

internal sealed class TimeMixedDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TimeMixed";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Time derivatives of the mixed weight and separation",
        H("Time derivatives of the mixed weight and separation"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("actual-moving-mixed-chart-time-jet"),
                DeclarationHandle.Create(Module + ".actual_moving_mixed_chart_time_jet"),
                H("Derivative of the mixed weight"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The moving offset contributes a product of the two direction coordinates. Direction motion contributes the derivative of the contact linear weight."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("actual-rotated-separation-time-jet"),
                DeclarationHandle.Create(Module + ".actual_rotated_separation_time_jet"),
                H("Derivative of the rotated separation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For nonzero k, the separation along the actual moving depths has time derivative 5kG₀ at contact. The rotation factors have vanishing first derivatives there."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TimeEnergy")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TransverseData"))
        ]));
}
