using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Estimation;

internal sealed class WinnersBiasDeterministicArmDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Nondegenerate centered two-point arms satisfy a strict winner's bias bound.",
        H("Strictness for independent two-point arms"),
        Blocks(
            Describe.Lean(DescribeId.Create("winners-bias-two-point-product-strict"),
                DeclarationHandle.Create(
                    "D5/S3/Estimation/WinnersBiasDeterministicArm.two_point_product_mean_max_lt"),
                H("Strict inequality on the product space"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let M ≥ 2. Arm i takes the value uᵢ > 0 with probability pᵢ ∈ (0,1) "
                        + "and −pᵢuᵢ/(1−pᵢ) otherwise. Under the independent product law, the "
                        + "expected maximum is strictly smaller than √((M−1)/(2M)) times "
                        + "the square root of the sum of the arm variances.")),
                    Paragraph(Text(
                        "Order the arms by decreasing up value and choose an arm with maximal "
                        + "down value. The first up arm gives the positive contribution, and "
                        + "the chosen arm gives the maximum when every arm is down. If there "
                        + "are arms after the chosen arm, the mixed term in the sum-of-squares "
                        + "identity makes the bound for its coefficient strict. If the chosen "
                        + "arm is last, its variance is positive and its coefficient is zero. "
                        + "This makes the bound using the total variance strict. The "
                        + "sum-of-squares identity is from Appendix E of Viakhirev, Borodin "
                        + "and Mkrtchian, arXiv:2610.31948v1."))),
                DescribeRole.Theorem))));
}
