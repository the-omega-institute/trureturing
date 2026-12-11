using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature;

internal sealed class WeightedHessianCapExpansionDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeightedHessianCapExpansion";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Compare weighted curvature at finite and zero cap",
        H("First-order cap expansion of weighted curvature"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weighted-cap-first-order"),
                DeclarationHandle.Create(Module + ".weighted_cap_first_order"),
                H("Uniform remainder through a closing gap"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Write H_c for the normalized Hessian with nonnegative weights "
                        + "α, β and γ, and H(O_0) for the unit outer Hessian at zero cap. "
                        + "At the same depth pair and Euclidean unit direction, put K(u,v) = 1/(2uv). "
                        + "For every δ > 0 there is C ≥ 0 such that for 0 ≤ c ≤ 1/2 and δ ≤ u < v ≤ 1, "
                        + "the absolute difference between H_c and H_0 + c(α+β)H(K) is at most "
                        + "C[(α+β)c² + βc + (β+γ)cv H(O_0)].")),
                    Paragraph(Text(
                        "Subtracting the unit outer and anchor costs from the unit inner cost cancels "
                        + "the pole at u = v. The residual is c times a rational function smooth at "
                        + "collision. The anchor admits an exact expansion with first term cK and "
                        + "a smooth remainder multiplied by c². Compactness bounds the Hessians of "
                        + "both smooth remainders, and the relative outer estimate controls the "
                        + "remaining singular term."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeightedCappedLimit")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/OuterHessianCapRelative")),
        ]));
}
