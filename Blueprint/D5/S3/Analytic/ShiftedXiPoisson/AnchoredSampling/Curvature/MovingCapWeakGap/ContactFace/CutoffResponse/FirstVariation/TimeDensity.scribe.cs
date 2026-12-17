using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation;

internal sealed class TimeDensityDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TimeDensity";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Time derivative of the polar cutoff density",
        H("Time derivative of the polar cutoff density"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("actual-cutoff-density-time-jet"),
                DeclarationHandle.Create(Module + ".actual_cutoff_density_time_jet"),
                H("Derivative of the weighted polar density"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Implicit differentiation gives the radial endpoint slope (b′−E′)/(2√a) for level slope b′. The correction with a factor t² has zero derivative. Away from the angular zero set, the density derivative combines the mixed weight, endpoint motion and separation. At radial fraction zero the density and its time derivative vanish at every angle."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TimeEnergy")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TimeMixed")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TransverseData"))
        ]));
}
