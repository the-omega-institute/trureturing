using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class ClockSignedIntervalDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/ProbabilityTransport/ClockSignedInterval.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A fixed signed separator for a paired history can be verified throughout a closed offset interval.",
        H("Exact interval checks for paired clock histories"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("exp-score-has-endpoint-or-stationary-max"),
                DeclarationHandle.Create(Prefix + "exp_score_has_endpoint_or_stationary_max"),
                H("Attainment at an endpoint or the negative-coefficient stationary point"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let A and B be real and let s be positive. On any nonempty closed interval, "
                            + "A times exp(s times u) plus B times exp(minus s times u) attains its "
                            + "maximum at an endpoint or at log(B divided by A) divided by twice s. "
                            + "Include the latter point when both A and B are strictly negative "
                            + "and the point belongs to the interval. Endpoint equality and singleton "
                            + "intervals are allowed.")),
                    Paragraph(Text(
                        "In the positive coordinate x equal to exp(s times u), the response is "
                            + "A times x plus B divided by x. At two positive arguments x and y the "
                            + "difference factors as the product of x minus y and the quantity "
                            + "A minus B divided by the product of x and y. "
                            + "For nonnegative B, the reciprocal term is convex. For negative B "
                            + "and nonnegative A the response is increasing. When A and B are "
                            + "negative, the difference relative to the positive square root of "
                            + "B divided by A is A times a square divided by x. The same difference "
                            + "factorization determines the endpoint maximum when that root is "
                            + "outside the interval. Boyd and Vandenberghe, Convex Optimization, "
                            + "section 3.1.5, gives reciprocal convexity as a power-function example."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("paired-certificate-iff-candidates"),
                DeclarationHandle.Create(Prefix + "paired_certificate_iff_candidates"),
                H("Exact candidate checks for one signed certificate"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix a finite history of paired commands, its observed real vector, and one "
                            + "real vector of signed weights. Use positive rates, a positive allowed "
                            + "offset radius b, and activation gaps of at least four b in index order. "
                            + "These gaps put the rates in strictly decreasing order. "
                            + "The nonempty closed interval of offsets lies inside the "
                            + "window from minus b to b. The certificate is strict at every offset "
                            + "of this interval exactly when the inequality holds at each cell's "
                            + "endpoint and applicable stationary candidates. At each candidate, add "
                            + "the tolerance times the sum of the absolute row weights to the "
                            + "signed column score and compare it with the signed observations.")),
                    Paragraph(Text(
                        "For a cell no later than the index of a paired command, its clipped response "
                            + "is active throughout the allowed window. Later cells contribute zero. "
                            + "Expanding each active hyperbolic sine leaves the same two exponential "
                            + "factors for the cell's rate, with coefficients obtained by summing "
                            + "the weighted command factors over the active rows. Each maximum is "
                            + "attained, so checking pointwise strict separation with these fixed "
                            + "weights is equivalent to checking all the indicated candidates. "
                            + "With nonnegative tolerance, ClockOffsetSeparation.no_fit_iff_separates "
                            + "then rules out every table at every offset in that interval."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("final-pair-strictly-improves-uniform-inflation"),
                DeclarationHandle.Create(Prefix + "final_pair_strictly_improves_uniform_inflation"),
                H("A final pair where direct interval checking is strictly stronger"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let the last rate in a nonempty finite family be the smallest. Require "
                            + "that rate to be positive and at most one, and let b be positive. "
                            + "The last rate's two effective commands are at most log three "
                            + "throughout the allowed window. There are readings at those two commands "
                            + "and one signed witness that strictly separates at zero tolerance "
                            + "on the whole window from minus b to b. A normalized table at center "
                            + "zero fits the same readings at tolerance twice b.")),
                    Paragraph(Text(
                        "The second command follows the first by b and every cell is active. "
                            + "The increase in every cell's response is at least the model gain "
                            + "times its rate times b. With weights one and minus one, take the "
                            + "second observation from the last cell at zero offset and reduce the "
                            + "first observation from that same value by half the gain times the "
                            + "smallest rate times b. The resulting signed observation is strictly "
                            + "above every column score throughout the window. Placing all mass at "
                            + "the last cell fits the two observations at center zero within twice b "
                            + "by WindowAdaptiveBudget.paired_command_bounds. Thus no strict witness "
                            + "passes the center test at that inflated tolerance.")),
                    Paragraph(Text(
                        "The 64 original rates in the first-prime window meet these conditions at "
                            + "b equal to ten to the power minus ten. The two commands form a fixed "
                            + "paired schedule. The population-mean model uses one common zero "
                            + "ordinate independent of the prepared clock-rate triple. "
                            + "D5.S3.Zeros.GRH.riemannHypothesis supplies the critical-line conclusion "
                            + "used in that spectral reduction. Numeric validation of observed "
                            + "readings requires bounds accurate enough to decide the strict comparisons."))),
                DescribeRole.Theorem))));
}
