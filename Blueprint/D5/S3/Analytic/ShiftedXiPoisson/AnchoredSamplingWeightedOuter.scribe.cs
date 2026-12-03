using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class AnchoredSamplingWeightedOuterDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Outer depth under separate reading tolerances",
        H("The anchored three-reading Nyman optimum"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weighted-outer-endpoint-criterion"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedOuter.weighted_outer_endpoint_criterion"),
                H("When an optimal design takes the largest available depth"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Take the original readings at depths zero, tx and ty, with 0 < x < y ≤ 1 "
                        + "and 0 < t ≤ 1. Their deterministic absolute error bounds are α ≥ 0, β > 0, "
                        + "and γ > 0 respectively. Right multiplication of the inverse matrix by "
                        + "diag(α, β, γ) scales its columns by these bounds. For every admissible "
                        + "scale the scaled operator norm attains its minimum. Every minimizer "
                        + "at every scale has y = 1 exactly when α ≤ γ. If γ < α, every minimizer "
                        + "at t = 1 has y < 1.")),
                    Paragraph(Text(
                        "The middle reconstruction row dominates each column in absolute value, "
                        + "so its sum gives the norm of the weighted inverse. Its inner-reading "
                        + "term gives the lower bound 3β/[x²(y − x)]. The bound restricts the search "
                        + "to a compact set where x and y − x stay positive, and the scalar row "
                        + "formula is continuous there.")),
                    Paragraph(Text(
                        "For α ≤ γ, fix x/y and increase y. Rationalizing the square roots "
                        + "shows that the rescaled row sum decreases strictly with ty. The "
                        + "additional factor y⁻³ decreases as well, so moving to y = 1 "
                        + "strictly improves any interior outer ratio. For γ < α and t = 1, "
                        + "keep x fixed and set y = 1 − s². The change proportional to s has "
                        + "a strictly negative coefficient and dominates the quadratic terms "
                        + "for an explicit small positive s."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingStability")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingUniqueness"))
        ]));
}
