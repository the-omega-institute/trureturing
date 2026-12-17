using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation;

internal sealed class SmoothDataDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/SmoothData";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Differential of the normalized face minimum",
        H("Differential of the normalized face minimum"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("actual-scaled-face-mass-level-first-order"),
                DeclarationHandle.Create(Module + ".actual_scaled_face_mass_level_first_order"),
                H("Differential of the normalized face minimum"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("A parameterized Hessian average extends the stationary normalized excess quotient through d=0. The transverse gap quotient extends with contact value one.")),
                    Paragraph(Text("On the affine face the contact quadratic has minimizing coordinate D/(H+D). Comparing the moving minimum with the value at that coordinate gives the first variation of the minimum from the parameter derivative of the affine-face energy."))),
                DescribeRole.Theorem)),
        [

        ]));
}
