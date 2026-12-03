using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class ClockMidpointToleranceDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/ProbabilityTransport/ClockMidpointTolerance.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two signed certificates detect the first-activation midpoint up to its least fitting tolerance.",
        H("Sharp tolerance for the first-activation midpoint"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("endpoint-midpoint-sharp-tolerance"),
                DeclarationHandle.Create(Prefix + "endpoint_midpoint_sharp_tolerance"),
                H("The least coordinate tolerance and its attaining table"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Use the same first pair of commands and endpoint midpoint, with positive "
                            + "first rate, positive radius, and an activation gap of at least four "
                            + "radii to each other cell. There is exactly one allowed offset at which "
                            + "the sum of the first-cell coordinates equals the sum of the midpoint "
                            + "coordinates. This offset lies strictly between zero and the positive "
                            + "endpoint. The least closed coordinate tolerance is the midpoint's "
                            + "second coordinate minus the first-cell second coordinate there. It "
                            + "is positive and is attained at the matching offset with all mass on "
                            + "the first cell.")),
                    Paragraph(Text(
                        "Write the two first-cell coordinates as x and y, given by a common "
                            + "positive gain times the hyperbolic sine at arguments t and t plus "
                            + "d. Here d is the first rate times the offset radius. For the "
                            + "sum-matching vector with coordinates x-star and y-star, equality of "
                            + "sums makes the two errors equal in magnitude and opposite in sign. "
                            + "To the left, monotonicity of the second coordinate forces at least "
                            + "this much error, even at full mass. To the right, the determinant "
                            + "with the matching vector has strictly negative sign. Nonnegative "
                            + "scaling cannot satisfy the two necessary coordinate inequalities "
                            + "at the threshold, and zero mass also fails them.")),
                    Paragraph(Text(
                        "Below the threshold, the left interval admits the fixed weights minus "
                            + "cosh(d) and one. This score is positive and increasing on the "
                            + "active response. The right interval admits the fixed weights "
                            + "minus y-star and x-star. Its score is nonpositive on every "
                            + "candidate column. Both observation gaps equal the least tolerance "
                            + "times the sum of the absolute weights, and both closed intervals "
                            + "include the matching offset.")),
                    Paragraph(Text(
                        "The 64 original first-prime rates satisfy the stated activation gap "
                            + "at radius ten to the power minus ten, with effective times strictly "
                            + "between log two and log three on this pair. Their application concerns "
                            + "exact background-subtracted population means on a fixed pair. "
                            + "The spectral reduction uses the critical-line location supplied by "
                            + "D5.S3.Zeros.GRH.riemannHypothesis and a common zero ordinate "
                            + "independent of the prepared rate triple."))),
                DescribeRole.Theorem))));
}
