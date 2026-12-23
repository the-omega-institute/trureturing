using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class AnchoredSamplingOptimizerPathsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Optimizer paths at unit scale",
        H("The two local minimizing ratios"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("scale-optimizer-paths-at-one"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingOptimizerPaths.scale_optimizer_paths_at_one"),
                H("Both optimizing ratios extend smoothly through unit scale"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let a(t) minimize the normalized cost F(t,r) and let b(t) minimize its "
                        + "extended quadratic-gap quotient about a(t), for 0 < t ≤ 1. Both paths "
                        + "extend as C¹ functions through t = 1 and agree with the original "
                        + "optimizers for admissible t near 1. The cost optimizer has derivative "
                        + "a′(1) = −Fᵣₜ(1,a(1))/Fᵣᵣ(1,a(1)).")),
                    Paragraph(Text(
                        "Stationarity gives Fᵣ(t,a) = 0 and "
                        + "Fᵣ(t,b)(b−a) − 2(F(t,b)−F(t,a)) = 0. At unit scale, the diagonal "
                        + "quotient value bounds Fᵣᵣ(1,a)/2 below by the minimum k(1) ≥ 64. "
                        + "Rational brackets for the unit-scale optimizers give Fᵣᵣ(1,b) > 138. "
                        + "Since k(1) < 69 and b(1) < a(1), the derivative of the second "
                        + "stationary equation with respect to b is nonzero. The implicit "
                        + "function theorem gives the local solutions. Strict convexity "
                        + "identifies them with the minimizing ratios on the admissible side.")),
                    Paragraph(Text(
                        "The extension concerns the optimizing ratios near unit scale. The "
                        + "sign of the derivative of the sharp coefficient and its ordering "
                        + "throughout the scale interval remain open here."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("endpoint-optimizer-sqrt-brackets"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingOptimizerPaths.endpoint_optimizer_sqrt_brackets"),
                H("Rational brackets for the unit-scale ratios"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "At unit scale, write a and b for the interior minimizing ratios of the "
                        + "cost and the extended gap quotient. Then √(1−a) belongs to "
                        + "[0.54341393,0.54341394], and √(1−b) belongs to [0.64051,0.64052]. "
                        + "Rational test points give opposite derivative signs on either side "
                        + "of each minimizer. Strict convexity places the minima between them. "
                        + "These enclosures apply to the unit-scale normalized cost of the "
                        + "original three-reading design."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingEndpointQuotient"))
        ]));
}
