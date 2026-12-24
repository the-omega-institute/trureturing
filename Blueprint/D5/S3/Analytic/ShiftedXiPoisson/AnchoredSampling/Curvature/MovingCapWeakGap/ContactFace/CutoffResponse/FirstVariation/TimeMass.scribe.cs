using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation;

internal sealed class TimeMassDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TimeMass";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Time derivative of the actual polar mass",
        H("Time derivative of the actual polar mass"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("actual-time-mass-jet"),
                DeclarationHandle.Create(Module + ".actual_time_mass_jet"),
                H("Integral of the time derivative of the density"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("With level a+b′t, the derivative is C₀(k+3(b′−7ka)/(2a)). Angular reflection and the half-turn cancel the cross and cubic terms and the horizontal mixed-weight derivative."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TimeDensity")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TransverseMass"))
        ]));
}
