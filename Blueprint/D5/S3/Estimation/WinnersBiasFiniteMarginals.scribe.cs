using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Estimation;

internal sealed class WinnersBiasFiniteMarginalsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite replacement of independent arms preserves their expected maximum and individual second moments.",
        H("Finite replacement and strictness under mixing"),
        Blocks(
            Describe.Lean(DescribeId.Create("winners-bias-finite-centered-two-point-mixture"),
                DeclarationHandle.Create(
                    "D5/S3/Estimation/WinnersBiasFiniteMarginals.finite_centered_two_point_mixture"),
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
                    "D5/S3/Estimation/WinnersBiasFiniteMarginals.finite_max_marginal_moments"),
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
                    "D5/S3/Estimation/WinnersBiasFiniteMarginals.finite_independent_max_moments"),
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
                    "D5/S3/Estimation/WinnersBiasFiniteMarginals.strictness_transfer_centered_product_mixture"),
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
                    "D5/S3/Estimation/WinnersBiasFiniteMarginals.finite_product_mean_lt_of_centered_mixture"),
                H("Applying the mixture bound to a finite product law"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "If each finite marginal equals its mixture pointwise, the "
                        + "product of those marginals evaluates each test function as "
                        + "a weighted sum of branch expectations. Apply this identity "
                        + "to the objective and to the nonnegative variance statistic "
                        + "to transfer the strict inequality to the product law."))),
                DescribeRole.Theorem))));
}
