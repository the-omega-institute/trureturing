using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class JointCappedZeroMomentsDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/JointCappedZeroMoments";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An equal-moment pair attains the qualifying zero-cutoff certificate exactly when two closed moment intervals meet.",
        H("First-moment matching at cutoff zero"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("zero-cutoff-common-padding"),
                DeclarationHandle.Create(Gid + ".zero_cutoff_common_padding"),
                H("Saturating common mass at cutoff zero"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a continuous readout on a compact real carrier, an equal-moment pair "
                    + "attaining the zero-cutoff certificate can reach the smaller of the "
                    + "budget and total cap mass. Add the same submeasure of the unused cap "
                    + "to both sides. The padding, the new addition and the remaining unused "
                    + "cap are all carried by the maximizing set."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("zero-cutoff-moment-intersection"),
                DeclarationHandle.Create(Gid + ".zero_cutoff_moment_intersection"),
                H("Moment intervals at the saturated mass"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Suppose the strict positive-deficit tail of the finite cap lies within "
                    + "the budget. The certificate is the greatest corrected payoff. A pair "
                    + "with equal first moments attains it exactly when the moment interval "
                    + "on the maximizing set meets the strict-tail moment plus the interval "
                    + "of plateau moments at the remaining saturated mass. Whenever the intervals meet, "
                    + "both measures can have the smaller of the budget and total cap mass."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("zero-cutoff-singleton-iff"),
                DeclarationHandle.Create(Gid + ".zero_cutoff_singleton_iff"),
                H("A unique maximizing point"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Suppose the strict positive-deficit tail fits within the budget and the maximizing "
                    + "set is a singleton. The plateau fill and the addition both concentrate "
                    + "at its coordinate. Equal-moment attainment of the cutoff certificate "
                    + "is equivalent to matching the first moment of the strict tail to its "
                    + "mass times that coordinate. The equation includes zero strict-tail mass."))),
                DescribeRole.Theorem))));
}
