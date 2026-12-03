using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class WindowAdaptiveStabilityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/ProbabilityTransport/WindowAdaptiveStability.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For a nonempty family of n plus one rates, n plus one adaptive commands control joint recovery under bounded error.",
        H("Uniform adaptive recovery inside separated activation intervals"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("exists-noisy-scan"),
                DeclarationHandle.Create(Prefix + "exists_noisy_scan"),
                H("One command per rate with bounded errors"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let the rates and the offset radius b be positive. For every pair of rates in activation "
                            + "order, let the later activation time exceed the earlier one by at "
                            + "least four times b. The two commands at a level are its activation "
                            + "time plus two and three times b. For these rates and radius, the policy "
                            + "and a positive constant are fixed. For every real history of length "
                            + "n plus one and every nonnegative error bound, a fit consists of a "
                            + "nonnegative unit-mass table and an offset of magnitude at most b. Its "
                            + "true mean at each command selected from the preceding observations "
                            + "lies within the error bound of the next observation. Any two fits to "
                            + "one history differ in the offset and every cell by at most the fixed "
                            + "constant times the error bound.")),
                    Paragraph(Text(
                        "Use one command per level until the reading exceeds its threshold. The "
                            + "thresholds increase geometrically from a first threshold c. When four times "
                            + "the error bound is strictly below c, earlier readings below or "
                            + "equal to threshold bound the total preceding mass. "
                            + "A crossing before the last level forces its mass to dominate that "
                            + "prefix. Take the second command there, then one per level through "
                            + "the penultimate cell. Normalization supplies the omitted final mass. "
                            + "With no earlier crossing, take one command at every cell. In this "
                            + "branch the final cell has at least three quarters of the mass in "
                            + "each fit under the small-error bound.")),
                    Paragraph(Text(
                        "For two fits, the earlier single readings form a triangular system. "
                            + "Its diagonal is bounded away from zero. The prefix error is bounded "
                            + "by a constant times the mean error plus the preceding mass times the "
                            + "offset gap. At a crossing, the cell's diagonal coefficients at the two "
                            + "commands and the two candidate offsets form a two-by-two determinant. "
                            + "By ThreeClockDelayStability.sinh_determinant "
                            + "it is proportional to the hyperbolic sine of the offset gap times the "
                            + "cell rate. On the final-cell branch the single diagonal "
                            + "coefficient has a uniform lower slope, and normalization controls "
                            + "the difference of the last masses. In both branches the mass bound "
                            + "absorbs the preceding error term. With the offset controlled, forward "
                            + "substitution bounds the first cells and normalization bounds the last. "
                            + "When four times the error bound reaches or exceeds c, the diameter of the "
                            + "parameter domain gives a bound with the same form.")),
                    Paragraph(Text(
                        "The estimate covers zero cells and offsets at the endpoints. Multiplying "
                            + "the mean gain by a positive factor multiplies all readings and their "
                            + "error bound by that factor. The original policy acts on the scaled "
                            + "history divided by the factor, and its error constant is divided by "
                            + "that factor.")),
                    Paragraph(Text(
                        "For the 64 three-clock rates, arrange the cells in activation order, then "
                            + "apply this result with absolute shared offset at most ten to the power minus ten, "
                            + "including both endpoints. Every "
                            + "selected command is one of the paired commands whose effective time "
                            + "stays strictly between log two and log three. Permuting the table "
                            + "back preserves all means and coordinatewise bounds. At zero error "
                            + "AdaptiveOffsetBudget.adaptive_transcript_collision excludes any "
                            + "smaller deterministic budget, since the clipped-sinh response is "
                            + "continuous in the offset. The optimum is 64 commands.")),
                    Paragraph(Text(
                        "The calibrated population mean assumes a common zero ordinate independent "
                            + "of the full clock-rate triple in one preparation. The declaration "
                            + "D5.S3.Zeros.GRH.riemannHypothesis puts the nontrivial zeros on the "
                            + "critical line in the spectral phase reduction. The trial count and "
                            + "confidence needed to estimate those means require separate bounds."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exists-explicit-noisy-scan"),
                DeclarationHandle.Create(Prefix + "exists_explicit_noisy_scan"),
                H("Explicit joint stability for distinct first-prime commands"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let the rate count N be positive. Each rate lies between one half and one "
                            + "and the offset radius b is positive and at most one. Require every "
                            + "activation gap to be at least four b and every effective paired command "
                            + "to be at most log three throughout the allowed offset interval. The "
                            + "policy reads N distinct times from the paired commands along every N-reading "
                            + "history. Any two nonnegative unit-mass tables with admissible offsets "
                            + "whose means each fit that history within eta differ by at most C times eta "
                            + "in offset and in every cell.")),
                    Paragraph(Text(
                        "The row magnitude and offset sensitivity are at most B equals two. "
                            + "The diagonal coefficient, its lower slope, and the paired determinant "
                            + "per unit offset difference are bounded below by M equals b divided "
                            + "by sixty-four. The determinant bound follows from the existing sinh "
                            + "identity, a gain of at least one quarter, rates at least one half "
                            + "and the inequality sinh z at least z for nonnegative z.")),
                    Paragraph(Text(
                        "The explicit C is stabilityConstant of N, b, B, M. "
                            + "Write D as one plus the quotient of one plus B times N by M, "
                            + "T as D to the power N, H as B times the quantity one plus B times N times T, "
                            + "and J as twice B times the quantity one plus H, plus twice H plus one. "
                            + "The geometric threshold ratio R is one plus two N over M times "
                            + "the sum of four B and four B times J over M. The first threshold "
                            + "c is R to the power one minus N. Put L equal to eight B times J "
                            + "over M times c, with M times c in the denominator. Then C is L "
                            + "plus N times T times the quantity two plus B times L, plus four times one plus "
                            + "twice b together divided by c.")),
                    Paragraph(Text(
                        "For the calibrated three-clock family take N equal to sixty-four and b "
                            + "equal to ten to the power minus ten. The original sorted rates and "
                            + "effective command times satisfy the displayed restrictions. This "
                            + "supplies an evaluable coefficient for the independent-batch confidence "
                            + "bound. It is a uniform guarantee for every legal history and can be "
                            + "numerically large."))),
                DescribeRole.Theorem))));
}
