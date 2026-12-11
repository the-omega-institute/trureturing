using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature;

internal sealed class WeightedNearMinimizerLocalizationDocument : IScribeDocumentDefinition
{
    private const string Curvature =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Locate near-minimizing normalized Hessian samples as the cap and total gap weight shrink",
        H("Near-minimizing weighted curvature"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weighted-near-minimizer-localization"),
                DeclarationHandle.Create(Curvature + "WeightedNearMinimizerLocalization.weighted_near_minimizer_localization"),
                H("The fourth-root depth gap and direction"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix α > 0 and let ε approach zero through positive values. Put s = ε^(1/4). "
                        + "Choose a share t eventually in [0,1] and a cap c eventually positive with c tending "
                        + "to zero and c/s bounded above. Use weights (α, αεt, αε(1−t)). "
                        + "There exist legal normalized samples (u,v,d) with 0 < u < v ≤ 1, Euclidean "
                        + "unit direction d, and finite-cap directional Hessian error o(s) above c^5 m, "
                        + "where m is the optimal physical modulus. Every such family satisfies "
                        + "(1−v)/s → 0, (v−u)/s → (6/5)^(1/4), and (d₁+d₂)²/s → 0.")),
                    Paragraph(Text(
                        "The finite-cap and zero-cap Hessians have matching cap increments at these samples "
                        + "and at their infima. The bound on c/s transfers the o(s) error to zero cap. "
                        + "Radial projection to (u/v,1) scales the zero-cap Hessian by v^5, so the projected "
                        + "sample remains nearly minimal. Its rescaled gap r lies in a compact positive interval. "
                        + "The profile 10r+4/r³ has a quadratic lower bound above its minimum, and the "
                        + "rotated Hessian retains a positive multiple of the squared diagonal component. "
                        + "The vanishing first-order value error therefore controls the gap and direction.")),
                    Paragraph(Text(
                        "The share and cap may vary along the limit. A bounded cap-to-scale ratio suffices even "
                        + "when the ratio has no limit. The transfer used here resolves the zero-cap error "
                        + "at scale s under that bound. The unbounded-ratio case requires a sharper comparison."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "WeightedJointCurvatureLimit")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "WeakOuterCurvatureLimit")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "WeightedCappedLimit")),
        ]));
}
