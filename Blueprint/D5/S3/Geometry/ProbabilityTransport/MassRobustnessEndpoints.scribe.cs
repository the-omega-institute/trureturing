using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class MassRobustnessEndpointsDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/MassRobustnessEndpoints";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Six support points suffice to test a hinge difference against a time-linear term.",
        H("Finite support certificate for ordinary-mass comparisons"),
        Blocks(Describe.Lean(
            DescribeId.Create("ae-hinge-fit-iff-endpoint-pairs"),
            DeclarationHandle.Create(Gid + ".ae_hinge_fit_iff_endpoint_pairs"),
            H("Pairwise test on at most six carrier points"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Suppose the measure is carried by a compact interval of positive times. Fix "
                    + "two thresholds and let F be their signed hinge difference. Intersect the "
                    + "support with the three closed pieces defined by the two cuts. Retain the "
                    + "minimum and maximum of each nonempty intersection.")),
                Paragraph(Text(
                    "For any tolerance d, a real slope fits the inequality |F(w) minus slope "
                    + "times w| at most d almost everywhere if and only if every pair x and y "
                    + "of retained points satisfies |y F(x) minus x F(y)| at most d times "
                    + "(x+y). The same points work at every tolerance.")),
                Paragraph(Text(
                    "A continuous inequality holds almost everywhere exactly when it holds "
                    + "on the support. The signed fitting residual is affine on each piece, "
                    + "so its absolute value is bounded by the larger endpoint value. At each "
                    + "retained point the admissible slopes form an interval. Comparing every "
                    + "lower endpoint with every upper endpoint gives the pairwise inequalities."))),
            DescribeRole.Theorem))));
}
