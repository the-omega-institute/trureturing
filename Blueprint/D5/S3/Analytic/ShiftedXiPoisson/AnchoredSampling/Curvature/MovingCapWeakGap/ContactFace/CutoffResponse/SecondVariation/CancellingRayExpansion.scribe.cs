using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation;

internal sealed class CancellingRayExpansionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The quadratic cutoff expansion on the cancelling ray",
        H("The quadratic cutoff expansion on the cancelling ray"),
        Blocks(Describe.Lean(
            DescribeId.Create("nyman-cancelling-ray-quadratic-expansion"),
            DeclarationHandle.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/CancellingRayExpansion.cancelling_ray_quadratic_expansion"),
            H("Uniform volume error after cancellation of the linear term"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("At a zero of the anchor radial numerator, the cancelling slope is strictly above the tangent of the contact curve. For small positive time the constrained Hessian infimum is attained with a common depth, and the normalized reference excess attains its minimum in the designated balance interval.")),
                Paragraph(Text("Divide the branch symmetric-difference volume by time times the cube of the distance above the contact curve. The cancelling ray removes its linear correction. After subtracting the constant term and dividing by time squared, the value approaches the reduced quadratic coefficient plus the linear response to the rescaled cutoff. The error bound holds uniformly for every bounded cutoff interval, all minimizing directions, and all reference minima in the balance interval."))),
            DescribeRole.Theorem))));
}
