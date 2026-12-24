using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class InfiniteReciprocalSurvivalDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/InfiniteReciprocalSurvival";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite positive tails locate the worst signed survival deficit at infinite reciprocal mass.",
        H("The worst survival threshold at infinite reciprocal mass"),
        Blocks(Describe.Lean(
            DescribeId.Create("infinite-weighted-survival-threshold"),
            DeclarationHandle.Create(Gid + ".infinite_weighted_survival_threshold"),
            H("An exact tail crossing locates the largest signed deficit"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Let c be positive, with P carried by (0,c] and Q carried by [c,∞). The "
                    + "correcting profile h is measurable, integrable and nonnegative. The "
                    + "residual profile g is integrable and may change sign. Their masses agree. "
                    + "The measure with density h(w)/w has infinite mass, while b, the integral "
                    + "of g(w)/w under Q, is positive.")),
                Paragraph(Text(
                    "Each positive tail of the weighted measure has finite mass. Continuity "
                    + "from below gives a positive cutoff a whose open tail has mass greater "
                    + "than b. The normalized finite tail has a quantile q in (a,c]. At q, "
                    + "the original open tail has mass at most b and the closed tail has mass "
                    + "at least b. These inequalities allow an atom at q.")),
                Paragraph(Text(
                    "For thresholds at or above a, truncation leaves the stop-loss integral "
                    + "unchanged. For 0 ≤ t < a the decrease from t to a is at least (a−t) times "
                    + "the mass of the open tail at a, so adding bt cannot make a threshold "
                    + "below a preferable. The residual is affine on [0,c], which makes q "
                    + "a maximizer of the signed deficit there.")),
                Paragraph(Text(
                    "A uniform absolute tolerance over t ≥ 0 is equivalent to bounding the signed deficit "
                    + "at q and the absolute residual on [c,∞). The chord estimate bounds the "
                    + "negative deficit by the error at c."))),
            DescribeRole.Theorem))));
}
