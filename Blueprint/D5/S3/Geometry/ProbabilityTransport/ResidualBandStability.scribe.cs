using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class ResidualBandStabilityDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/ResidualBandStability";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Reciprocal-weighted density error and the stability of a chosen band minimum.",
        H("Stability of a minimum on an oriented survival band"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("stable-under-budget"),
                DeclarationHandle.Create(Gid + ".stable_under_budget"),
                H("Tail gaps sufficient for retaining a minimizing threshold"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Orient the density so that it is nonnegative almost everywhere on the open "
                        + "band (l,r). Use its reciprocal-weighted measure on the open band and the "
                        + "signed slope b from the closed upper ray. At a proposed minimizing "
                        + "threshold q, the open tail must lie at least the error budget below b "
                        + "if q < r. The closed tail must lie at least the budget above b if l < q.")),
                    Paragraph(Text(
                        "The shifted slopes give linear growth away from q by the error budget times "
                        + "the distance. The positive-part kernel bounds the change of a residual "
                        + "difference by the same distance times the integral of |e(w)/w|, where e "
                        + "is the signed density error. Thus q remains a minimum for all errors "
                        + "at or below the budget, including errors of either sign in the open band."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("stable-iff-tail-budget"),
                DeclarationHandle.Create(Gid + ".stable_iff_tail_budget"),
                H("The exact error budget with mass on the upper ray"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For finite Q with positive mass on [r,∞), both applicable gap bounds are "
                        + "also necessary. A signed constant on that ray leaves the open-band "
                        + "measure unchanged. Dividing the desired signed tilt by the integral of "
                        + "1/w on the ray realizes that tilt at reciprocal error equal to its "
                        + "absolute value.")),
                    Paragraph(Text(
                        "The two extreme tilts force the two shifted tail inequalities. At a "
                        + "closed endpoint only the direction into the band contributes a bound. "
                        + "When the endpoints coincide every perturbation retains the single "
                        + "threshold. Equality in a gap can allow additional minimizing thresholds."))),
                DescribeRole.Theorem))));
}
