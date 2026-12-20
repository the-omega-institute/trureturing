using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature;

internal sealed class WeightedHessianCapExpansionDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeightedHessianCapExpansion";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Compare weighted curvature at finite and zero cap",
        H("Smooth cap correction and relative outer Hessian error"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weighted-cap-first-order"),
                DeclarationHandle.Create(Module + ".weighted_cap_first_order"),
                H("Uniform remainder through a closing gap"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Write H_c for the normalized Hessian with real weights α, β and γ, "
                        + "H_0 for the limiting Hessian with the same weights, and H(O_0) for the "
                        + "unit outer Hessian at zero cap. Evaluate each Hessian at the same depth pair "
                        + "(u,v) and any real direction d. Put K(u,v) = 1/(2uv). "
                        + "For each b < 1 and δ > 0 there is a single C ≥ 0 such that for "
                        + "0 ≤ c ≤ b and δ ≤ u < v ≤ 1, "
                        + "the absolute difference between H_c and H_0 + c(α+2β)H(K) is at most "
                        + "C[(|α+β|c² + |β|c³)(d₁²+d₂²) + |β+γ|cv H(O_0)].")),
                    Paragraph(Text(
                        "For unit inner, outer and anchor costs I_c, O_c and A_c, subtracting "
                        + "O_c and A_c from I_c cancels the pole at u = v. The exact residual is cK "
                        + "plus c³(u²+v²−uv)/[2uv(2−cu)(2−cv)]. The anchor contributes another cK "
                        + "and a smooth term multiplied by c². Therefore the effective anchor "
                        + "weight α+β and the inner weight β both contribute to the linear coefficient. "
                        + "Compactness bounds the norms of the two smooth remainder Hessians, "
                        + "and the relative outer estimate bounds the remaining singular term, "
                        + "whose error can still be linear in c.")),
                    Paragraph(Text(
                        "The positive depth floor keeps the smooth remainders away from the pole at "
                        + "zero depth. For example, the pure anchor remainder along the radial direction "
                        + "diverges when both depths approach zero at a fixed ratio. Strict ordering "
                        + "keeps the original gap denominators nonzero and gives the outer Hessian its "
                        + "nonnegative sign. The cap and upper depth bounds keep the physical depths "
                        + "below one. At c = v = 1 the pure outer relative error in direction (1,0) "
                        + "diverges as u tends to one. The relative term retains its sign for nonnegative "
                        + "cap. The smooth terms include the squared Euclidean length because directional "
                        + "Hessians scale quadratically."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeightedCappedLimit")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/OuterHessianCapRelative")),
        ]));
}
