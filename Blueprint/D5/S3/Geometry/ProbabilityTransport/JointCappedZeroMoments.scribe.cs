using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class JointCappedZeroMomentsDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/JointCappedZeroMoments";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An equal-moment pair attains the qualifying zero-cutoff certificate exactly when two closed moment intervals meet.",
        H("First-moment matching at cutoff zero"),
        Blocks(
            Paragraph(Text(
                "Let the carrier be a nonempty compact set of real coordinates, let the readout "
                + "be continuous on the carrier, and let the finite cap be carried by it. Fix "
                + "a slope and a common mass budget. Subtract slope times coordinate from the "
                + "readout and take the deficit from its maximum on the carrier. The maximizing "
                + "set is the zero-deficit set within the carrier. The zero-cutoff certificate "
                + "is the integral of the deficit against the cap.")),
            Describe.Lean(
                DescribeId.Create("saturated-mass-bounds"),
                DeclarationHandle.Create(Gid + ".saturated_mass_bounds"),
                H("Tail bounds for the saturated mass"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The finite cap is carried by a set on which the fixed comparison point maximizes "
                    + "the slope-corrected readout. If the positive-deficit tail fits the budget, the "
                    + "smaller of total cap mass and budget lies between that strict-tail mass and the "
                    + "mass of the closed nonnegative-deficit tail."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("zero-cutoff-common-padding"),
                DeclarationHandle.Create(Gid + ".zero_cutoff_common_padding"),
                H("Saturating common mass at cutoff zero"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "An equal-moment pair attaining the zero-cutoff certificate under the original "
                    + "cap and budget can reach the smaller of the "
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
