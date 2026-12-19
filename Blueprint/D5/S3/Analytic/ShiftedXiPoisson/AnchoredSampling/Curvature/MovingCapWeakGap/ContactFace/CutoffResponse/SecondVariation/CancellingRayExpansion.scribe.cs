using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation;

internal sealed class CancellingRayExpansionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The quadratic cutoff expansion on the cancelling ray",
        H("The quadratic cutoff expansion on the cancelling ray"),
        Blocks(Describe.Lean(
            DescribeId.Create("nyman-cancelling-ray-quadratic-expansion"),
            DeclarationHandle.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/CancellingRayExpansion.cancelling_ray_cutoff_threshold"),
            H("Uniform sign change across the rescaled cutoff threshold"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("At a zero of the anchor radial numerator, the cancelling slope is strictly above the tangent of the contact curve. For small positive time the constrained Hessian infimum Q is attained with a common depth, and the normalized reference excess has a unique interior minimum on the designated balance interval for each attaining pair. The face value divided by the square of the vertical gap is common to those minima.")),
                Paragraph(Text("Divide the branch symmetric-difference volume by time times the cube of the vertical gap between the ray and the contact curve. Compare the arcsine and supplementary arcsine gates at the strict sampling cutoff Q plus t squared times the minimizing reference excess plus t to the fourth times the squared gap times the rescaled cutoff. The cancelling ray removes its linear correction. After subtracting the constant term and dividing by time squared, the value approaches the reduced quadratic coefficient plus the linear response to the rescaled cutoff. The error bound holds uniformly for every bounded cutoff interval, all minimizing directions, and all reference minima in the balance interval. The response coefficient is positive. At any prescribed positive distance below or above the asymptotic threshold given by minus the reduced quadratic coefficient divided by the response coefficient, the normalized volume lies strictly below or above its leading constant, respectively."))),
            DescribeRole.Theorem))));
}
