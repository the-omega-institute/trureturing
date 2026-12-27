using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Probability;

internal sealed class GaussianPairComparisonDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Analytic/Probability/GaussianPairComparison.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Expectation comparisons for block-swap invariant observables under centered product Gaussian densities.",
        H("Gaussian expectation bounds under block exchange"),
        Blocks(
            Describe.Lean(DescribeId.Create("gaussian-pair-density"),
                DeclarationHandle.Create(Owner + "density"), H("Paired Gaussian density"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two blocks each have d coordinates. The coordinates are independent and centered. Within each block the variance is constant and positive in the comparisons below."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("gaussian-pair-scale-bounds"),
                DeclarationHandle.Create(Owner + "scale_swap_bounds"), H("Positive-scale invariant observables"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For positive block variances a and b, let m be their harmonic mean. Let the observable be integrable against the unit-variance reference and nonnegative almost everywhere. Assume block-swap invariance almost everywhere and invariance almost everywhere for each positive scaling. Reference integrability makes the mean finite, and positivity allows the pointwise density comparisons to be integrated. Its expectation is at least the isotropic expectation times (m/√(ab))^d, and at most the isotropic expectation times the average of (a/√(ab))^d and (b/√(ab))^d.")),
                    Paragraph(Text("The geometric mean of the two swapped densities is proportional to the common-variance density at m. The sum of the two swapped densities is bounded by the sum of the scaled common-variance densities at a and b. This follows from the matching order of the two block exponential factors. Common positive scaling makes all three isotropic expectations agree."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("gaussian-pair-mixed-moment"),
                DeclarationHandle.Create(Owner + "mixed_integral"), H("Mixed second moment of likelihood ratios"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For signed parameters r and s of absolute value less than one, use paired variances 1+r, 1−r and 1+s, 1−s. Multiplying the densities and dividing by the unit-variance reference gives a normalized Gaussian product times (1−rs)^(−d). The two new variances are (1+r)(1+s)/(1−rs) and (1−r)(1−s)/(1−rs)."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("gaussian-pair-covariance-bound"),
                DeclarationHandle.Create(Owner + "swap_covariance_bound"), H("Bound without a scaling hypothesis"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For a signed parameter r with |r| < 1 and paired variances 1+r, 1−r, take a square-integrable observable under the isotropic reference whose block-swap invariance holds almost everywhere. Square integrability allows the Cauchy–Schwarz comparison. The squared change of expectation is bounded by the product of the observable's reference variance and the variance of the averaged likelihood ratio.")),
                    Paragraph(Text("Average the likelihood ratios at r and −r. The mixed second moment gives its variance as the average of (1−r²)^(−d) and (1+r²)^(−d), minus one. For an observable taking values in [0,1] almost everywhere, Bhatia–Davis bounds its variance by its isotropic mean times one minus that mean."))),
                DescribeRole.Theorem))));
}
