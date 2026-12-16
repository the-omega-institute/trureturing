using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace;

internal sealed class WholeChartVolumeLowerBoundDocument : IScribeDocumentDefinition
{
    private const string Contact =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A lower bound on the whole reflected signed chart",
        H("The endpoint volume scale"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("whole-chart-lower-bound-at-endpoint"),
                DeclarationHandle.Create(Contact + "WholeChartVolumeLowerBound.whole_chart_lower_bound_at_endpoint"),
                H("The full chart volume has a positive lower bound at scale t⁴d³/e"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                          "Fix a radial root and a real normalized cutoff ℓ. Use the contact curve W, "
                        + "write d = w−W(t) and e = t+|w−k|, and center the reference energy at its "
                        + "unique interior minimum on the common face interval. For the resulting "
                        + "strict cutoff Q+t²E(m)+t⁴d²ℓ, let V be the full signed-chart disagreement "
                        + "volume. There is a c > 0 with eV ≥ c t⁴d³ sufficiently near contact "
                        + "on the side t > 0 and d > 0, uniformly over attaining references.")),
                    Paragraph(Text(
                          "Take the feasible width B = λ e^(-2/3) with a small fixed λ > 0. "
                        + "The normalized model comparison error is bounded by C/B + L λ^(3/2). "
                        + "Choose λ so that the second term is small relative to the positive "
                        + "model coefficient and let the first term vanish. The whole chart "
                        + "contains that box and has finite measure at each positive scale. "
                        + "The matching upper bound and the leading coefficient of the full chart "
                        + "remain open."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create(Contact + "ActualBoxVolumeRate"))]));
}
