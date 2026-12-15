using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap;

internal sealed class ContactBranchActiveRateDocument : IScribeDocumentDefinition
{
    private const string Moving =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite-scale estimates at moving-cap contact",
        H("Quantitative comparison with the tilted contact profile"),
        Blocks(Describe.Lean(
            DescribeId.Create("active-finite-scale-comparison"),
            DeclarationHandle.Create(Moving + "ContactBranchActiveRate.active_finite_scale_comparison"),
            H("Uniform comparison on the active side"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                      "At a radial root, use H=5A, radial coefficient D, positive stationary center "
                    + "k=(3b/(2A))^(1/5), and zero-scale angular separation G. The twice continuously "
                    + "differentiable contact curve W⋆ starts at k. For (t,W) near (0,k) with t>0, the Hessian "
                    + "infimum is attained, and a minimizing sample has upper depth 1 exactly when W≤W⋆(t).")),
                Paragraph(Text(
                      "Let W=W⋆(t)−d, with t and d sufficiently small and positive and 0<s≤d. "
                    + "Let ℓ=d/s and E be the two-branch disagreement event at scaled excess s² "
                    + "for any attaining reference. One constant C bounds "
                    + "ℓ |vol(E)/(ts³)−Φ(−ℓ)| by C(t+d+s).")),
                Paragraph(Text(
                      "In active depth coordinates, the cap setback makes the normal width scale as s²/d. "
                    + "The local energy, mixed Hessian entry and angular separation have uniform linear "
                    + "error estimates on the bounded contributing depth set. Outside a thin energy band, "
                    + "the exact angular widths give the integrated error. The band has measure linear "
                    + "in its thickness because the normal energy derivative is bounded below after "
                    + "the shear that completes the square."))),
            DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("centered-finite-scale-comparison"),
                DeclarationHandle.Create(Moving + "ContactBranchActiveRate.centered_finite_scale_comparison"),
                H("Uniform comparison for relative offsets at least minus one"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                          "At a radial root, use the attained capped Hessian, the contact curve W⋆, "
                        + "the constants H, D, k and G, and the signed angular disagreement event E "
                        + "of the uniform contact profile. For sufficiently small t,s>0 and |w−k|, "
                        + "put L=(w−W⋆(t))/s. For every L≥−1 and every capped attaining reference, "
                        + "|vol(E)/(ts³)−Φ(L)|≤C(t+s+|w−k|) with a common constant C.")),
                    Paragraph(Text(
                          "Center the depth chart at the actual scaled attaining depth. The exact "
                        + "angular width and the model density have a uniform linear error away from "
                        + "the energy and feasibility bands. Completing the square gives a planar "
                        + "annulus bound for the first band. The feasible-face estimate gives a strip "
                        + "bound on the common support for the second. Large positive L places both "
                        + "feasible cuts outside the support, so the same rate applies through saturation."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactCapCurvature")),
         DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactDeficit")),
         DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactBranchUniformProfile"))]));
}
