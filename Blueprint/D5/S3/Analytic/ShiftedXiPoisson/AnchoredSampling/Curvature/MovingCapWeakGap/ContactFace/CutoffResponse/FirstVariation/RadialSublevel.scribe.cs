using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation;

internal sealed class RadialSublevelDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/RadialSublevel";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Smooth endpoints for radial sublevels",
        H("Smooth endpoints for radial sublevels"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("smooth-compact-radial-sublevel"),
                DeclarationHandle.Create(Module + ".smooth_compact_radial_sublevel"),
                H("Smooth endpoints for radial sublevels"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("At the base parameter the radial excess is r²−a, with a>0. The positive zero is interior to the radial interval and the radial derivative is nonzero there.")),
                    Paragraph(Text("The implicit function theorem gives the local zero. Compactness gives a common neighborhood over the sample parameters. Positivity of the radial derivative above half the base radius and negativity below it identify the entire strict sublevel as [0,R)."))),
                DescribeRole.Theorem)),
        [

        ]));
}
