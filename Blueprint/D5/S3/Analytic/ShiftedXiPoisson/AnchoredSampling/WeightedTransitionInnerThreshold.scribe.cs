using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling;

internal sealed class WeightedTransitionInnerThresholdDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The optimal inner depth across the weighted endpoint",
        H("Matching stationary slopes give a continuously differentiable optimal inner depth"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weighted-inner-threshold-cont-diff"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionInnerThreshold"
                    + ".weighted_inner_threshold_contDiff"),
                H("The optimal inner depth is continuously differentiable across the threshold"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "At scale one, fix positive anchor and inner tolerances α and β. "
                        + "For γ = α − δ ≥ 0, let xδ be the inner depth of an actual minimum "
                        + "over 0 < x < v ≤ 1. Let Hxx be the second inner derivative of the "
                        + "baseline cost at (x₀, 1). The inner depth is continuously differentiable "
                        + "near δ = 0 with derivative 3 / ((1 − x₀)² Hxx) > 0 at zero.")),
                    Paragraph(Text(
                        "For δ ≤ 0 the endpoint criterion fixes v = 1. The endpoint cost "
                        + "subtracts δ(4 − x)/(1 − x) from the baseline cost. Its inner derivative "
                        + "is strictly increasing on (0, 1). The local implicit stationary point "
                        + "therefore agrees with the actual minimum. For δ > 0 the optimizer "
                        + "follows the analytic branch in the signed outer-root coordinates.")),
                    Paragraph(Text(
                        "At equal tolerances, the inner stationary equation has parameter "
                        + "derivative −3/(1 − x₀)² and inner derivative Hxx > 0. Its outer-root "
                        + "derivative vanishes by evenness. Differentiating along both branches "
                        + "gives the same first derivative, so the inner depth is C¹ across zero."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionAnalytic")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionQuadratic")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedOuter")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingOptimizerPaths"))
        ]));
}
