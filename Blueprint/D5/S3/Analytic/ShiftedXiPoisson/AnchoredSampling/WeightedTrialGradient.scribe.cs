using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling;

internal sealed class WeightedTrialGradientDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Certify a weighted trial design from both partial derivatives",
        H("Certify the inner and outer physical depths"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weighted-trial-gradient-certificate"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTrialGradient"
                    + ".weighted_trial_gradient_certificate"),
                H("Joint physical depth errors from the two trial partial derivatives"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Assume alpha > gamma >= 0 and beta > 0. At the attained scale-one "
                        + "stationary pair, the inner depth minimizes its slice and the outer "
                        + "partial derivative vanishes. For any legal trial pair in 0 < a < b < 1, "
                        + "let ra and rb bound the absolute partial derivatives at that same pair. "
                        + "Each physical depth error is at most 64 times the square root of "
                        + "ra squared plus rb squared, divided by 81 beta.")),
                    Paragraph(Text(
                        "Retaining the quadratic contributions from a and b-a gives convexity "
                        + "of the log inner-weight term after subtracting one quarter of the sum "
                        + "of both coordinate squares. The positive floor transfers the bound "
                        + "to the cost. Along the segment from the stationary point to the trial, "
                        + "convexity orders the endpoint derivatives after the quadratic subtraction. "
                        + "Cauchy–Schwarz gives the distance estimate in transformed coordinates. "
                        + "The physical depth map is two-Lipschitz.")),
                    Paragraph(Text(
                        "For inexact evaluation, supply certified bounds for the two partials "
                        + "at the chosen legal pair."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedOuterResidual"))
        ]));
}
