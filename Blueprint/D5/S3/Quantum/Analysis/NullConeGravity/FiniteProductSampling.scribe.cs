using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.NullConeGravity;

internal sealed class FiniteProductSamplingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite product observations control an additive difference when the sum has positive rectangle increments.",
        H("Finite product sampling"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("finite-product-noise-lower-bound"),
                DeclarationHandle.Create("D5/S3/Quantum/Analysis/NullConeGravity/FiniteProductSampling.finite_product_noise_lower_bound"),
                H("Noise lower bound on the sampling grid"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Consider real arrays P and N on three ordered rows and columns, with one additional thin row and column. The array N is additive on the three-by-three grid. The thin differences of N have absolute bounds θx and θy. For P, successive thin increments are separated by at least Lx and Ly in the two directions. Every wide rectangle has increment at least B. These three increment bounds are positive.")),
                    Paragraph(Text("If all fifteen sampled products |PN| are bounded by ε and the absolute center value of N is d, then ε is at least max(0,d−θx−θy)/(4/B+4/Lx+4/Ly). In each direction two of the three thin increments have magnitude at least half their gap. Their intersection gives four corners where additivity bounds N from below in terms of d and ε. Comparing the four products with the wide rectangle increment gives the stated estimate.")),
                    Paragraph(Text("The radiation experiment uses this finite sampling argument to control an equal-time covariance difference from Wick-square pair observations. The passage from mixed derivatives to rectangle increments and the regularity estimates are established in the written analysis. [Wick-square stability experiment](https://github.com/the-omega-institute/trureturing-experiments/pull/3234)"))),
                DescribeRole.Theorem)
        ), []));
}
