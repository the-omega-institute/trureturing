using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Estimation.SequentialDecisionRisk;

internal sealed class ExactAdjacentPoissonBayesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Estimation/SequentialDecisionRisk/ExactAdjacentPoissonBayes";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A bounded reward makes the clamped ceiling optimal and ties every unmarked birth.",
        H("The finite adjacent Poisson decision witness"),
        Blocks(
            Paragraph(Text(
                "Fix natural numbers lo ≤ hi and 0 < h < lo. The parameter labels run from lo−h to hi+h, "
                + "and the actions from lo to hi+1. With a strictly positive base weight c on these labels, "
                + "a row of exponent e has weight c(t)t^e. At step j, the increment is supported on j−h "
                + "and j+h. It equals −1 at j−h and c(j−h)(j−h)^j divided by c(j+h)(j+h)^j at j+h. "
                + "The reward at action i sums the steps lo ≤ j < i and subtracts its minimum over the "
                + "actions for the given label. Row-weighted sums omit the positive row normalizer.")),
            Theorem("marked-row-density", "endpoint_density", "The marked Poisson exponent",
                "For positive integer t, the Poisson count weight at k multiplied by t^((r+s)/L) "
                + "equals exp(−t)t^(k+(r+s)/L)/k!. Here r and s are endpoint lengths in the physical "
                + "application, where the private return length L is positive."),
            Theorem("adjacent-increment", "posterior_step", "Exact weighted adjacent increment",
                "For lo ≤ j ≤ hi and any real exponent e, the row-weighted reward of action j+1 "
                + "minus that of j equals c(j−h)(j−h)^e times the quantity "
                + "((j+h)/(j−h))^(e−j)−1. The increment vanishes at e=j."),
            Theorem("clamped-maximizer", "clamped_optimizer_and_reassignment", "The clamped ceiling maximizes reward",
                "For any real exponent e, the ceiling clamped to the action interval belongs to the "
                + "interval. The row-weighted gain of reassigning it to any action in that interval "
                + "is nonpositive, including when the exponent has the fractional endpoint contribution."),
            Theorem("unmarked-birth-tie", "mark_free_birth_equality", "Exact unmarked birth tie",
                "For each natural count k, evaluate the actions assigned to exponents k and k+1 "
                + "under the source exponent k. Their row-weighted rewards agree. When k lies outside "
                + "the step interval the two actions coincide."),
            Theorem("poisson-reward-range", "poisson_reward_bounds", "The Poisson reward lies in the unit interval",
                "With c(t)=exp(−t), every admissible action has reward in [0,1] at every natural label. "
                + "For each label at most one positive and one negative step can contribute to an interval "
                + "of steps. The logarithm bound makes the positive step at most one."),
            Theorem("finite-reassignment", "finite_reassignment_and_birth", "Aggregate gains of finite moves",
                "Each move has a source and destination triple of two endpoint lengths in [0,L) and a "
                + "natural count. The source weights include its factor 1/k!. For any finite family "
                + "of moves with nonnegative rates, the rate-weighted gain sums to a nonpositive value. "
                + "For any finite set of counts and real birth rates, the gain summed over births "
                + "k to k+1 at the unmarked endpoints is zero."),
            Theorem("finite-zero-mass-pairing", "poisson_zero_mass_pairing", "Half-L1 control for finite zero-mass fields",
                "At a fixed natural label, take a nonempty finite set of observations, each with an "
                + "assigned real exponent. For any signed field of total mass zero, the negative "
                + "pairing against the Poisson reward evaluated at the clamped actions is at most "
                + "one half of the sum of absolute signed masses."),
            Paragraph(Text(
                "These are the finite decision ingredients of the exact-slope argument for "
                + "Meyerovitch and Young’s Question 6.1. Identifying the physical deficiency with "
                + "its variational problem and taking the ordered large-horizon and large-interval "
                + "limits require further results.")))));

    private static DocumentBlock Theorem(string id, string name, string heading, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + name), H(heading),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
