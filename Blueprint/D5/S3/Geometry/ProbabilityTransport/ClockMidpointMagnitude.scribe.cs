using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class ClockMidpointMagnitudeDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/ProbabilityTransport/ClockMidpointMagnitude.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A positive quotient gives the sharp midpoint tolerance and its cubic scale.",
        H("Magnitude of the first-activation midpoint tolerance"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("midpoint-rationalized-tolerance"),
                DeclarationHandle.Create(Prefix + "midpoint_fits_iff_rationalized_tolerance"),
                H("Exact tolerance as a positive quotient"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Use the fixed first pair of commands and the midpoint of the two endpoint "
                            + "first-cell responses. Write d for the product of the positive first rate "
                            + "and the positive radius. The activation gap to each other cell is at "
                            + "least four radii. At the sum-matching offset, the shifted hyperbolic "
                            + "argument z satisfies sinh(z) = cosh(d) sinh(5d/2). The coordinate error "
                            + "is the gain times sinh(d/2) times the difference between "
                            + "cosh(d) cosh(5d/2) and cosh(z). The difference of the squares of the "
                            + "two factors is sinh(d) squared. Division by their positive sum gives "
                            + "the stated quotient and the exact closed fitting criterion. For d at most one thousandth, the two cubic bounds apply to this same threshold after multiplying by the gain."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("midpoint-cubic-limit"),
                DeclarationHandle.Create(Prefix + "midpoint_tolerance_factor_cubic_limit"),
                H("The normalized cubic coefficient"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The two numerator factors normalized by d tend to one half and one, "
                        + "with the second factor squared. The denominator tends to two. The "
                        + "tolerance divided by the gain and by d cubed therefore tends to "
                        + "one quarter through positive d. For a fixed positive first rate, "
                        + "this applies along admissible positive radii tending to zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("midpoint-finite-cubic-bounds"),
                DeclarationHandle.Create(Prefix + "midpoint_tolerance_factor_bounds"),
                H("Cubic bounds for normalized radii up to one thousandth"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For positive d at most one thousandth, the hyperbolic sine factors "
                            + "are bounded below by their arguments and above by 101/100 times "
                            + "their arguments. The denominator lies between 2 and 21/10. "
                            + "Combining these bounds gives the explicit two-sided inequality.")),
                    Paragraph(Text(
                        "The original first pair has first rate 387/512 and calibration radius "
                            + "ten to the power minus ten. Both effective times remain strictly "
                            + "between log two and log three throughout the offset window. With "
                            + "gain log(2) over sqrt(2) the least "
                            + "tolerance is strictly between five and six times ten to the power "
                            + "minus thirty-two. This precision concerns the two exact, calibrated "
                            + "background-subtracted population means. Sampled readings require a "
                            + "verified error bound. The spectral reduction uses the critical-line "
                            + "location from D5.S3.Zeros.GRH.riemannHypothesis and one zero ordinate "
                            + "shared independently of the rate triple."))),
                DescribeRole.Theorem))));
}
