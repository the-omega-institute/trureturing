using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation;

internal sealed class ChartMassDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/ChartMass";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "First variation of the actual uncut chart mass",
        H("First variation of the actual uncut chart mass"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("actual-uncut-mass-derivative"),
                DeclarationHandle.Create(Module + ".actual_fixed_interval_polar_mass_hasFDerivAt"),
                H("First variation of the actual uncut chart mass"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The actual normalized energy and mixed weight agree with their smooth extensions on the stationary branch. In polar coordinates the base mixed weight is proportional to r sin θ and the base separation is positive.")),
                    Paragraph(Text("The uncut mass is differentiable in the two physical parameters and the level. Its value at contact is 32k(√a)³/(3G₀√H). For any two fixed disk radii greater than √a, the masses agree in a neighborhood of contact."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/PolarShell")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/PolarMass")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/SmoothData"))
        ]));
}
