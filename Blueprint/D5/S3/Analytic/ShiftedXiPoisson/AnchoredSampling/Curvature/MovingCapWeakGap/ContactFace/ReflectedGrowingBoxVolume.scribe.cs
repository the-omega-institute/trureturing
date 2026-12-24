using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace;

internal sealed class ReflectedGrowingBoxVolumeDocument : IScribeDocumentDefinition
{
    private const string Contact =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The growing-box volume of the quadratic reflected gates",
        H("Translated ellipses give a three-halves volume law"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("growing-model-mass"),
                DeclarationHandle.Create(Contact + "ReflectedGrowingBoxVolume.growing_model_mass"),
                H("Leading volume and square-root error"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                          "Fix A, G, a, k > 0 and a real normalized cutoff ℓ. For B > 0 define "
                        + "c±(u,b) = (Au² + Gb² ∓ 4kab − ℓ)/(2a) and clip each c± to [0,B]. "
                        + "Let M(B) integrate the absolute difference of the clipped thresholds "
                        + "over the base square [−B,B]². There are B₀ > 0 and C ≥ 0 such that for "
                        + "B ≥ B₀ the difference between M(B) and "
                        + "16k(2a)^(3/2) B^(3/2)/(3G√A) has absolute value at most C√B.")),
                    Paragraph(Text(
                          "Completing the square in b turns the model gates at each fixed inward "
                        + "coordinate v into translates of one ellipse. For large B the horizontal "
                        + "box walls lie outside those ellipses for every v in [0,B]. Slices with "
                        + "nonpositive level are empty. If the two "
                        + "centers are ±s and the horizontal intervals have half width r, their "
                        + "disagreement length is 4 min(s,r). The two bounds on the integral of "
                        + "that length reduce to shifted square-root integrals in v.")),
                    Paragraph(Text(
                          "The constants may depend on ℓ. A statement for actual Hessian gates on "
                        + "boxes whose width grows with the contact parameters requires estimates "
                        + "along the selected growth of that width."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create(Contact + "ReflectedBoxVolume"))]));
}
