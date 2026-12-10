using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Polynomial;

internal sealed class DencilThreshold77Document : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Dencil's full-interval endpoint comparison for odd degrees at least 61.",
        H("Dencil's endpoint minimum from degree 61"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("dencil-endpoint-minimum-of-odd-degree-ge-61"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/Polynomial/DencilThreshold77.endpoint_minimum_of_odd_degree_ge_61"),
                H("Odd degrees at least 61"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "For odd n ≥ 61, 1 < α ≤ 2, and −1 ≤ x ≤ 1, the gap "
                    + "Q(α,n)(x) − Q(α,n)(−1) is at least "
                    + "normalizer(α,n)² (α−1)(2−α)(x+1)/10000. The gap vanishes "
                    + "exactly when α = 2 or x = −1. This gives the endpoint inequality in "
                    + "Conjecture 24.1 of arXiv:2612.04540v1 for odd n ≥ 61."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("dencil-endpoint-minimum-of-odd-degree-ge-67"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/Polynomial/DencilThreshold77.endpoint_minimum_of_odd_degree_ge_67"),
                H("Odd degrees at least 67"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "For odd n ≥ 67, 1 < α ≤ 2, and −1 ≤ x ≤ 1, the gap "
                    + "Q(α,n)(x) − Q(α,n)(−1) is at least "
                    + "normalizer(α,n)² (α−1)(2−α)(x+1)/10000. The gap vanishes "
                    + "exactly when α = 2 or x = −1. This gives the endpoint inequality in "
                    + "Conjecture 24.1 of arXiv:2612.04540v1 for odd n ≥ 67."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("dencil-endpoint-minimum-of-odd-degree-ge-77"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/Polynomial/DencilThreshold77.endpoint_minimum_of_odd_degree_ge_77"),
                H("Odd degrees at least 77"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "For odd n ≥ 77, 1 < α ≤ 2, and −1 ≤ x ≤ 1, the gap "
                    + "Q(α,n)(x) − Q(α,n)(−1) is at least "
                    + "normalizer(α,n)² (α−1)(2−α)(x+1)/10000. The gap vanishes "
                    + "exactly when α = 2 or x = −1. This gives the endpoint inequality in "
                    + "Conjecture 24.1 of arXiv:2612.04540v1 for odd n ≥ 77."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "For 1 < α < 2, put t = α−1 and x = −cos u. On the unit disk the two "
                + "radial arguments are e^(−iu) and e^(iu). Their moduli are reciprocal, "
                + "so one is at most one. The paired bound retains the parameter factors t and t² and controls "
                + "the difference of the smooth error from its endpoint value. The reflected "
                + "density gives a limiting secant of at least 2(1−t)/25, strengthened to 179(1−t)/2000 for t ≥ 17/20, with additional "
                + "linear and quadratic terms in x+1 used on the middle interval.")),
            Paragraph(Text(
                "Cauchy's derivative estimate bounds the removable oscillatory cross "
                + "quotient at zero. This controls the oscillatory gain on both short arcs, "
                + "and the middle arc comparison preserves that gain. For 3/4 ≤ x ≤ 1 "
                + "the Abel comparison gives a lower bound of one hundredth of the second "
                + "lag weight, which dominates the stated margin.")))));
}
