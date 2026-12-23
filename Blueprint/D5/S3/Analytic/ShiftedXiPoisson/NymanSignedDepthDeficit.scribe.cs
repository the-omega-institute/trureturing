using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanSignedDepthDeficitDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The first correction to the normalized depth remainder is determined by a tail moment and a spectral term.",
        H("Signed correction at a repeated maximal depth rate"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("normalized-remainder-signed-deficit"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanSignedDepthDeficit.normalizedRemainder_signed_deficit"),
                H("Uniform signed depth deficit"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix b > 0, a finite tail of rates in [0, b), and an integer m ≥ 1. "
                        + "The depth list D contains m + 1 copies of b and the given tail, in any order. "
                        + "For the rescaled tail T of rates t/b, let M be the product of 1/(1 − u) "
                        + "over u in T, and let μ be the sum of u/(1 − u) over T. At order n ≥ 0 and "
                        + "spectral argument s ≥ 0, write q = bs/(1 + bs). Normalize the positive remainder "
                        + "by multiplying by 1 + bs and dividing by bⁿ times (n + m choose m). "
                        + "The deficit of that normalized value from M differs from M(μ + q)m/(n + m) by at most C/(n + 1)². "
                        + "One constant C ≥ 0 works for all n, s and permutations D.")),
                    Paragraph(Text(
                        "At maximal rate one, the deficit for a single unit rate is the omitted "
                        + "zero-spectral tail mass minus the current coefficient at the given spectral argument. "
                        + "Summing the omitted masses over all orders counts each coefficient of order j "
                        + "exactly j + 1 times. The geometric tail recurrence gives total M(1 + μ). "
                        + "The sum of the current coefficients cancels the order-zero spectral boundary "
                        + "except for the contribution that leaves M(μ + q).")),
                    Paragraph(Text(
                        "For two unit rates, the finite prefix sum of the one-rate deficits plus the order-zero "
                        + "spectral boundary approaches this signed coefficient geometrically, uniformly in the "
                        + "spectral argument. With more unit rates, each prefix sum raises the "
                        + "binomial degree by one. The bounded order-zero terms and summed geometric error have "
                        + "degree at least two lower than that of the leading normalization. The ratio of adjacent binomial "
                        + "weights gives m/(n + m), and the ratio two degrees apart is bounded by a constant "
                        + "times (n + 1)⁻². For an empty tail with two unit rates the signed formula is exact.")),
                    Paragraph(Text(
                        "In the paired integral, the depth factor uses spectral argument u² and order "
                        + "n + k + 1 for a gap vector with n + 1 coordinates and cutoff k. "
                        + "The deficit is subtracted from M to give the normalized depth factor."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanUniformDepthDeficit")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanCriticalPairing")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanFiniteGapMovingDepth"))
        ]));
}
