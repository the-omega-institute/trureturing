using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope;

internal sealed class StabilityDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/Stability";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A corrected payoff gap bounds the distance of a first-moment difference to the interval of exact optimizers.",
        H("Stability of the cutoff moment interval"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("qualifying-cutoff-moment-stability"),
                DeclarationHandle.Create(Gid + ".qualifying_cutoff_moment_stability"),
                H("Distance to the optimal moment interval"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix a continuous readout on a nonempty compact real carrier and a finite cap carried "
                        + "by it. Choose a point maximizing the readout after subtracting the slope times the "
                        + "coordinate. The deficit is the difference between that maximum and the corrected "
                        + "readout. At a nonnegative cutoff the strict-tail cap mass is at most the common "
                        + "budget. For a positive cutoff the closed-tail cap mass is at least the budget.")),
                    Paragraph(Text(
                        "The distance of a feasible pair's first-moment difference to the exact optimal "
                        + "interval is bounded for every positive scale. The first term is the effective common "
                        + "mass times the supremum distance to the interval between the maximizing coordinates, "
                        + "taken over points with deficit smaller than the scale. The second term is the "
                        + "carrier diameter times the sum of a cap-mass term and the payoff gap divided by "
                        + "the scale. The cap-mass term is the smaller of the effective common mass and the "
                        + "larger of the two punctured half-band cap masses.")),
                    Paragraph(Text(
                        "Use the budget as the effective mass at a positive cutoff. At cutoff zero use the "
                        + "smaller of the budget and total cap mass. Common padding preserves the original "
                        + "payoff and moment difference. Replacing the removal tail and resizing the same "
                        + "plateau produces a feasible optimizer together with addition on the maximizing set. "
                        + "The old and repaired removals share a submeasure. Their remainders both have mass "
                        + "equal to the larger of the removal below the cutoff and the missing strict-tail "
                        + "capacity. The estimate permits fractional fills of atoms at the cutoff."))),
                DescribeRole.Theorem))));
}
