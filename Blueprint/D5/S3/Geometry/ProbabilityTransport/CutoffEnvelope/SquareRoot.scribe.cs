using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope;

internal sealed class SquareRootDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/SquareRoot";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Linear cutoff bands and quadratic contact growth give a square-root bound on moment distance.",
        H("Square-root stability of cutoff moments"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("mass-sq-le-two-mul-integral-of-punctured-band"),
                DeclarationHandle.Create(Gid + ".mass_sq_le_two_mul_integral_of_punctured_band"),
                H("Quadratic integral cost for a positive measure"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let a finite measure be carried by the positive set of an integrable "
                        + "function. Suppose the mass with value strictly between zero and a positive scale "
                        + "is at most a nonnegative coefficient times that scale. The square of the total "
                        + "mass is at most twice the coefficient times the integral of the function.")),
                    Paragraph(Text(
                        "The layer-cake identity integrates the mass at or above each scale. The punctured "
                        + "band bound makes this mass at least the total mass minus the coefficient times "
                        + "the scale. Integrating this linear lower bound up to the ratio of the mass to "
                        + "the coefficient gives the result for a positive coefficient. For zero coefficient "
                        + "the lower bound is constant, and integrability forces the mass to vanish."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("qualifying-cutoff-moment-stability-sqrt"),
                DeclarationHandle.Create(Gid + ".qualifying_cutoff_moment_stability_sqrt"),
                H("Square-root distance to the optimal moment interval"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Use a continuous readout and a finite supported cap on a nonempty compact real "
                        + "carrier. Choose a maximizing coordinate of the corrected readout and a qualifying "
                        + "nonnegative cutoff. Assume the squared distance to the interval between the "
                        + "maximizing coordinates is bounded by a real multiple of the deficit. "
                        + "Assume both punctured cutoff half-band masses are bounded by a common "
                        + "nonnegative multiple of the scale for every positive scale.")),
                    Paragraph(Text(
                        "The same submeasure of the unused cap pads both sides to the effective common "
                        + "mass. The moment difference and corrected payoff are preserved. At a positive "
                        + "cutoff the effective mass is the budget. At zero it is the smaller of the "
                        + "budget and total cap mass. The payoff gap splits into the integral of the "
                        + "addition deficit and the sum of the two removal hinge integrals.")),
                    Paragraph(Text(
                        "The distance to the complete optimal interval is at most the square root of "
                        + "the product of the effective mass, the contact-growth coefficient and the "
                        + "addition deficit, plus the diameter times the square root of twice the band "
                        + "coefficient times the larger removal hinge integral. The first term follows from "
                        + "Cauchy–Schwarz. The second follows by applying the quadratic cost bound to "
                        + "each removal violation and repairing the removal at the same mass. The sum of the "
                        + "hinge integrals also bounds their maximum. Cauchy–Schwarz then gives the "
                        + "square root of the total gap times the sum of "
                        + "the effective mass times the contact-growth coefficient and twice the band "
                        + "coefficient times the square of the diameter. A negative contact-growth "
                        + "coefficient forces the deficit to vanish on the carrier and every loss term "
                        + "to be zero."))),
                DescribeRole.Theorem))));
}
