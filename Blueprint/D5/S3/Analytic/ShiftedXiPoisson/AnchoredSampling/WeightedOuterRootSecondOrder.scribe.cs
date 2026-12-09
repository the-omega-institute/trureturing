using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling;

internal sealed class WeightedOuterRootSecondOrderDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Second-order displacement of the scale-one outer root",
        H("The clipping threshold near its tangent"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weighted-outer-root-second-order"),
                DeclarationHandle.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedOuterRootSecondOrder"
                    + ".weighted_outer_root_second_order"),
                H("Positive second-order coefficient of the outer root"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix positive tolerances α and β. For each δ in [0, α], select a minimizer "
                        + "(x(δ), v(δ)) of the original weighted inverse cost at scale one and "
                        + "outer tolerance γ = α − δ, over 0 < x < v ≤ 1. Let x₀ = x(0), "
                        + "s = 1 − x₀ and D = 4A(x₀) + α(2 − x₀), where A is the scale-one "
                        + "inner cost term. Set C = s/D and q(δ) = √(1 − v(δ)). As δ tends "
                        + "to zero from above, (q(δ) − Cδ)/δ² tends to "
                        + "E = 2s(2s + 1)/D², and E is strictly positive.")),
                    Paragraph(Text(
                        "The exact outer stationarity equation writes q(δ)/δ as a quotient "
                        + "along the analytic optimizer. At the threshold its denominator is D/2. "
                        + "The inner stationarity equation gives s A′(x₀) = −A(x₀) − α/4, "
                        + "so the terms proportional to the derivative of the inner depth cancel "
                        + "in the quotient rule. The remaining derivative is E."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "The exact clipping criterion compares r = √(1 − t) to q(δ). Along "
                + "r = Cδ + λδ², a fixed λ < E gives a slack cap for sufficiently small positive δ, "
                + "and a fixed λ > E gives strictly active clipping. At λ = E the quotient limit "
                + "leaves the comparison undecided."))),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionAnalytic")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionInnerCurvature")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionOuterRegularity")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionQuadratic")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedOuter"))
        ]));
}
