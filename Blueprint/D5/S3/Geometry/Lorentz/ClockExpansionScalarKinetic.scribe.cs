using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Lorentz;

internal sealed class ClockExpansionScalarKineticDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A positive homogeneous expansion coefficient forces a negative scalar kinetic value even after the clock and auxiliary responses are included.",
        H("Constrained scalar kinetic value with clock–expansion mixing"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("negative-constrained-kinetic"),
                DeclarationHandle.Create("D5/S3/Geometry/Lorentz/ClockExpansionScalarKinetic.negative_constrained_kinetic"),
                H("An exact negative constrained kinetic value"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Use the explicit real quadratic form with positive Planck, lapse-gradient and clock coefficients. The positive homogeneous expansion coefficient is D. The momentum k is positive, and the rod kinetic coefficient exceeds k squared times the absolute value of the shift-gradient coefficient.")),
                    Paragraph(Text("Set the scalar metric velocity to one and the rod velocity to zero. Set the clock velocity to minus three times the completed clock–trace mixing to cancel that residual at zero lapse and shift. There is a unique pair of real lapse and shift amplitudes minimizing the kinetic value at the prescribed velocities.")),
                    Paragraph(Text("The minimum is minus three times the Planck coefficient times D, minus the square of the shift source divided by twice the shift stiffness after minimizing the lapse. The correction is strictly negative. Completing both auxiliary squares proves the minimum and its uniqueness.")),
                    Paragraph(Text("In the flat material-reference model the explicit kinetic form comes from the scalar ADM reduction. The homogeneous action and that identification are separate physical calculations."))),
                DescribeRole.Theorem)
        ), []));
}
