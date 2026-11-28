using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Estimation;

internal sealed class WinnersBiasDeterministicArmDocument : IScribeDocumentDefinition
{
    private static LibraryNoteRef Source =>
        LibraryNoteRef.Create("D5/L/Estimation/viakhirevborodinmkrtchian2026winnersbias");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Equality in the sharp winner’s bias bound for independent arms forces a deterministic zero arm.",
        H("A deterministic arm at equality in the winner’s bias bound"),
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
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("winners-bias-two-point-product-zero-floor"),
                DeclarationHandle.Create(
                    "D5/S3/Estimation/WinnersBiasDeterministicArm.two_point_product_mean_max_with_zero_le"),
                H("The bound with a zero floor"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "With n nondegenerate centered two-point arms and a deterministic "
                        + "zero arm, the expected maximum is bounded by √(n/(2(n+1))) times "
                        + "the square root of the total variance. Additional zero arms give "
                        + "the same maximum. With no nondegenerate arms the objective is zero."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("winners-bias-finite-centered-two-point-mixture"),
                DeclarationHandle.Create(
                    "D5/S3/Estimation/WinnersBiasDeterministicArm.finite_centered_two_point_mixture"),
                H("A centered finite marginal as a mixture"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "A centered finite probability law of positive second moment is a "
                        + "mixture of a possible atom at zero and centered two-point laws "
                        + "with one strictly negative and one strictly positive atom. The "
                        + "weights reconstruct the expectation of every real test function. "
                        + "Their sum over two-point components is strictly positive.")),
                    Paragraph(Text(
                        "Write wᵢ for the mass at label i with value zᵢ. Assign a pair "
                        + "zᵢ < 0 < zⱼ the weight (zⱼ−zᵢ)wᵢwⱼ/b, where b is the sum of "
                        + "wⱼzⱼ over positive values. Centeredness makes b equal to the "
                        + "sum of −wᵢzᵢ over negative values. Positive second moment makes "
                        + "b positive. Each pair has a centered law with masses "
                        + "zⱼ/(zⱼ−zᵢ) and −zᵢ/(zⱼ−zᵢ) at the two values."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("winners-bias-finite-max-marginal-moments"),
                DeclarationHandle.Create(
                    "D5/S3/Estimation/WinnersBiasDeterministicArm.finite_max_marginal_moments"),
                H("Replacing one marginal"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "A finite weighted sample of a square-integrable arm preserves "
                        + "its first and second moments and its expected maximum against "
                        + "an independent integrable competitor. The conditional objective "
                        + "x ↦ E[max(x,Y)] is 1-Lipschitz, so it is integrable against the "
                        + "original arm. Exact finite moment cubature then applies to the "
                        + "three functions together."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("winners-bias-exact-finite-product-replacement"),
                DeclarationHandle.Create(
                    "D5/S3/Estimation/WinnersBiasDeterministicArm.finite_independent_max_moments"),
                H("Exact replacement of an independent family"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For M ≥ 2, an independent family of centered square-integrable real "
                        + "arms admits finite weighted marginals with the same expected maximum, "
                        + "mean zero in each arm, and the original variances as second moments. "
                        + "A second moment vanishes precisely when the original arm is almost "
                        + "surely zero.")),
                    Paragraph(Text(
                        "Mutual independence factors the joint law into the product of the "
                        + "marginals. Fubini separates the arm being replaced from the maximum "
                        + "of the other current arms. Apply finite moment cubature to that arm "
                        + "and repeat on the updated product, preserving the expected maximum "
                        + "at every step."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("winners-bias-strictness-through-product-mixture"),
                DeclarationHandle.Create(
                    "D5/S3/Estimation/WinnersBiasDeterministicArm.strictness_transfer_centered_product_mixture"),
                H("Strictness under mixing"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Each marginal assigns positive mass to the nondegenerate "
                        + "components. Selecting one positive-weight component per arm "
                        + "gives a product branch of positive weight. Its strict inequality "
                        + "makes the weighted sum strict when all other branches satisfy "
                        + "the nonstrict bound. Cauchy–Schwarz bounds the weighted mean "
                        + "of the square roots by the square root of the weighted mean."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("winners-bias-finite-product-mixture-bound"),
                DeclarationHandle.Create(
                    "D5/S3/Estimation/WinnersBiasDeterministicArm.finite_product_mean_lt_of_centered_mixture"),
                H("Applying the mixture bound to a finite product law"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "If each finite marginal equals its mixture pointwise, the "
                        + "product of those marginals evaluates each test function as "
                        + "a weighted sum of branch expectations. Apply this identity "
                        + "to the objective and to the nonnegative variance statistic "
                        + "to transfer the strict inequality to the product law."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("winners-bias-deterministic-arm-claim"),
                DeclarationHandle.Create("D5/S3/Estimation/WinnersBiasDeterministicArm.claim"),
                H("The deterministic-arm conjecture"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "On an arbitrary probability space, let M ≥ 2 and let the M real, "
                    + "square-integrable, mean-zero arms be mutually independent. If the "
                    + "total variance V is positive and the expected maximum equals "
                    + "√((M−1)/(2M))√V, one arm is zero almost surely."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("winners-bias-deterministic-arm-result"),
                DeclarationHandle.Create("D5/S3/Estimation/WinnersBiasDeterministicArm.result"),
                H("Equality forces an almost surely zero arm"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Exact finite replacement preserves the expected maximum, each "
                        + "mean and each variance. Place all replacement values and zero "
                        + "on one finite support, summing the masses of repeated labels. "
                        + "The centered two-point mixtures reconstruct the masses there "
                        + "pointwise. Their product branches evaluate the maximum and "
                        + "the sum of squared coordinates as Bernoulli expectations.")),
                    Paragraph(Text(
                        "A zero component sends both Bernoulli outcomes to zero. Use one "
                        + "such component as the floor and retain any further zero components "
                        + "as zero-valued arms in the remaining M−1 slots. The zero-floor bound "
                        + "then has the sharp constant for M arms. Every all-nondegenerate "
                        + "branch has a strict deficit. If every original variance is "
                        + "positive, such a branch has positive mixture weight, so the "
                        + "expected maximum is strictly below the bound. Equality thus "
                        + "forces a zero variance, which gives an almost surely zero arm."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("viakhirev-borodin-mkrtchian-deterministic-arm"),
                    ResolutionKind.Proved)))));
}
