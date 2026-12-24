using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling;

internal sealed class WeightedTransitionAnalyticDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Analytic continuation of the weighted optimizer",
        H("The signed square-root coordinate is analytic across the weighted endpoint"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weighted-optimizer-root-analytic"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionAnalytic.weighted_optimizer_root_analytic"),
                H("Analytic continuation of the optimum in the signed square-root coordinate"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "At scale one, fix positive anchor and inner tolerances α and β and let "
                        + "(xδ, vδ) minimize the original weighted cost over 0 < xδ < vδ ≤ 1, "
                        + "with γ = α − δ and 0 ≤ δ ≤ α. "
                        + "There is a real-analytic pair through (x₀, 0) that agrees with "
                        + "(xδ, √(1 − vδ)) for all sufficiently small positive δ.")),
                    Paragraph(Text(
                        "The admissible gap at the baseline keeps the denominators nonzero near "
                        + "(x₀, 0). The inner stationary equation differentiates the signed cost in x. "
                        + "The outer equation is qD − δN = 0. At δ = 0 the signed cost is even in q, "
                        + "so the inner equation has zero q derivative. Along δ = q = 0 the outer "
                        + "equation is identically zero and its x derivative vanishes. The inner "
                        + "diagonal entry is strictly positive by expanding the baseline cost into "
                        + "positive inverse-power terms. The other diagonal entry is D at the baseline, "
                        + "which is positive by the quadratic transition calculation.")),
                    Paragraph(Text(
                        "The analytic implicit-function theorem gives a local solution to both "
                        + "equations. Convergence of the actual minimizing pair and local uniqueness "
                        + "identify the positive-δ branch. The extension uses a signed q, while the "
                        + "physical optimum has v = 1 for γ ≥ α."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionQuadratic")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedOuter")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingOptimizerPaths"))
        ]));
}
