using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class JointCappedCompactDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/JointCappedCompact";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Relaxing the positive additions preserves capped readout bounds on compact support.",
        H("Capped readout bounds on compact support"),
        Blocks(Describe.Lean(
            DescribeId.Create("capped-readout-bound-iff-relaxed"),
            DeclarationHandle.Create(Gid + ".capped_readout_bound_iff_relaxed"),
            H("Exact upper bounds after relaxing additions"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Let the finite reference measure have compact support on the real line. "
                    + "Assume the readout is continuous on the support and the baseline is nonnegative "
                    + "almost everywhere. A bound holds for every capped signed density conserving "
                    + "the mass and first moment precisely when it holds for the difference of "
                    + "positive measures of equal mass and first moment. The common mass is at most "
                    + "half the absolute-cost budget. The removal is dominated by the baseline "
                    + "measure and the addition is supported on the reference support.")),
                Paragraph(Text(
                    "The positive and negative parts of a density give a feasible measure pair. "
                    + "For the reverse direction, normalized restrictions to small neighborhoods "
                    + "approximate the moment vectors of individual support points. Convexity "
                    + "and integration extend the approximation to a probability measure.")),
                Paragraph(Text(
                    "At an interior mean, mixing with an absolutely continuous probability measure "
                    + "on the opposite side corrects the mean exactly. At an endpoint mean both "
                    + "measures concentrate at that endpoint, and the dominated removal provides "
                    + "an absolutely continuous replacement. Radon–Nikodym derivatives then give "
                    + "a feasible signed density with arbitrarily close readout and the original removal cap."))),
            DescribeRole.Theorem))));
}
