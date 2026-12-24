using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation;

internal sealed class TransverseMassDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TransverseMass";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Transverse derivative of the actual uncut mass",
        H("Transverse derivative of the actual uncut mass"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("actual-transverse-mass-jet"),
                DeclarationHandle.Create(Module + ".actual_transverse_mass_jet"),
                H("Transverse derivative of the actual uncut mass"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For every disk radius greater than √a, the derivative of the actual uncut mass along the zero-time line with level slope b′ is 3b′/(2a) times its contact value. The angular integrals of |sin θ| cos θ and |sin θ| cos³ θ vanish on the symmetric polar interval, so only the level slope contributes."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/TransverseData")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/ChartMass")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/PolarMass"))
        ]));
}
