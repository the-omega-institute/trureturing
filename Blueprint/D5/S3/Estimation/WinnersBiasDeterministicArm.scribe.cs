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
            Describe.Lean(DescribeId.Create("winners-bias-finite-product-mixture-bound"),
                DeclarationHandle.Create(
                    "D5/S3/Estimation/WinnersBiasDeterministicArm.finite_product_mean_lt_of_centered_mixture"),
                H("Applying the mixture bound to a finite product law"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For a finite index set, give each arm a finite outcome set and "
                        + "a finite component set. Its marginal mᵢ(x) equals the sum of "
                        + "wᵢ(a)Kᵢ(a,x) over components a, pointwise in x. Each weight "
                        + "wᵢ(a) and kernel value Kᵢ(a,x) is nonnegative. The weights "
                        + "sum to one for each arm, and each arm's designated subset "
                        + "of components has positive total weight.")),
                    Paragraph(Text(
                        "Let f be a real objective and v a nonnegative real statistic on "
                        + "outcome tuples, and let c ≥ 0. On each branch, sum f and v "
                        + "against the product of the selected kernels. Assume the branch "
                        + "sum of f is at most c times the square root of the branch sum "
                        + "of v, with strict inequality whenever every selected component "
                        + "is designated. Choosing one positive-weight designated "
                        + "component per arm gives a strict branch of positive product weight. "
                        + "Then the sum of f against the product of the original marginals "
                        + "is strictly below c times the square root of the corresponding "
                        + "sum of v. The proof expands both sums into branch sums and applies "
                        + "the strictness transfer for product mixtures."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("winners-bias-total-variance"),
                DeclarationHandle.Create("D5/S3/Estimation/WinnersBiasDeterministicArm.totalVariance"),
                H("Total variance"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For a measure P on a measurable space and M real arms Z indexed by "
                    + "Fin M, totalVariance P Z is the sum over the arms of their Mathlib "
                    + "variances with respect to P."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("winners-bias-expected-maximum"),
                DeclarationHandle.Create("D5/S3/Estimation/WinnersBiasDeterministicArm.winnerBias"),
                H("Expected pointwise maximum"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For a measure P on a measurable space and M real arms Z indexed by "
                    + "Fin M, winnerBias P Z is the real integral with respect to P of "
                    + "the pointwise real supremum of the range of the arms. This supremum "
                    + "is their maximum when the family is nonempty."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("winners-bias-sharp-constant"),
                DeclarationHandle.Create("D5/S3/Estimation/WinnersBiasDeterministicArm.sharpConstant"),
                H("Sharp independent-arm constant"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For a natural arm count M, sharpConstant M is √((M−1)/(2M)), "
                    + "with M cast to the reals before subtraction and division."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("winners-bias-deterministic-arm-claim"),
                DeclarationHandle.Create("D5/S3/Estimation/WinnersBiasDeterministicArm.claim"),
                H("The deterministic-arm conjecture"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "On an arbitrary probability space, let M ≥ 2 and let the M real, "
                    + "square-integrable, mean-zero arms be mutually independent. If the "
                    + "total variance V is positive and the expected maximum equals "
                    + "√((M−1)/(2M))√V, there exists a fixed arm index whose arm "
                    + "is zero almost surely under the original probability measure."))),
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
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("viakhirev-borodin-mkrtchian-deterministic-arm"),
                    ResolutionKind.Proved)))));
}
