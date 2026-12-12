using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature;

internal sealed class WeightedShrinkingCapLocalizationDocument : IScribeDocumentDefinition
{
    private const string Curvature =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Center the curvature at the smooth corner correction for arbitrary shrinking caps",
        H("Near-minimizing curvature for shrinking caps"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weighted-shrinking-cap-localization"),
                DeclarationHandle.Create(Curvature + "WeightedShrinkingCapLocalization.weighted_shrinking_cap_localization"),
                H("Centered curvature and the fourth-root design"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "A legal sample has 0 < u < v ≤ 1 and d₁²+d₂² = 1. "
                        + "There is a universal C ≥ 0. For all nonnegative weights (α, β, γ), "
                        + "caps 0 ≤ c ≤ 1/2 and legal samples with u ≥ 1/3, the centered "
                        + "Hessian satisfies |H_c−H_0−J_c| ≤ C c [H_0−4(α+β)]. The same C "
                        + "applies to every choice of shrinking cap and weak-gap weights below.")),
                    Paragraph(Text(
                        "Fix α > 0 and put s = ε^(1/4) as ε approaches zero from above. "
                        + "Take t eventually in [0,1] and weights (α, αεt, αε(1−t)). "
                        + "Let c be eventually positive with c tending to zero. Let H_c and H_0 be the "
                        + "finite- and zero-cap normalized directional Hessians, M = c^5 m be the "
                        + "finite-cap infimum, and L be the zero-cap infimum. For the exact smooth "
                        + "corner correction J_c, there is a constant K ≥ 0 such that "
                        + "|M−L−J_c| ≤ K c s for all sufficiently small ε > 0.")),
                    Paragraph(Text(
                        "Write B = 4(α+β). With the universal C, eventually "
                        + "|M−L−J_c| ≤ C c (L−B). At the same ε, every legal sample with "
                        + "1/3 ≤ u < v ≤ 1 satisfies the bounds "
                        + "(1−C c)(H_0−L)−2 C c (L−B) ≤ H_c−M "
                        + "≤ (1+C c)(H_0−L)+2 C c (L−B).")),
                    Paragraph(Text(
                        "For every eventually legal sample family (u,v,d), the error (H_c−M)/s "
                        + "tends to zero exactly when (1−v)/s tends to zero, (v−u)/s tends "
                        + "to (6/5)^(1/4), and (d₁+d₂)²/s tends to zero. The limits allow arbitrary "
                        + "variation in the relative magnitudes of c and s.")),
                    Paragraph(Text(
                        "The smooth part of the cap expansion consists of the first anchor correction, "
                        + "the second anchor correction, and the smooth inner remainder. J_c is this "
                        + "weighted sum of directional Hessians at depths (1,1) in direction (1,−1)/√2. "
                        + "At the corner the two diagonal entries in each smooth Hessian agree. "
                        + "The centered change in its directional value is therefore proportional to "
                        + "(d₁+d₂)². Away from the corner, bounded third derivatives give a depth estimate.")),
                    Paragraph(Text(
                        "The zero-cap anchor excess controls both the depth displacement and the directional "
                        + "square. Adding the relative estimate for the singular outer Hessian bounds the "
                        + "centered cap error by a constant times c times the zero-cap excess above "
                        + "4(α+β) on the comparison box 1/3 ≤ u < v ≤ 1. The zero-cap minimum and "
                        + "finite-cap trial points with arbitrarily small error lie in this box. "
                        + "Comparison gives the centered infimum bound and transfers o(s) excess "
                        + "in both directions. Applying the same comparison to the auxiliary cap s recovers the fourth-root "
                        + "geometry from its existing bounded-ratio characterization."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "WeightedNearMinimizerLocalization")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "WeightedJointCurvatureLimit")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "WeightedHessianCapExpansion")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "WeakOuterCurvatureLimit")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "OuterHessianCapRelative")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "PureAnchorCurvatureLimit")),
        ]));
}
