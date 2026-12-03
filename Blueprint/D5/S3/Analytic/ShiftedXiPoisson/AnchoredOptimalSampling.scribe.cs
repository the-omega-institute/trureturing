using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class AnchoredOptimalSamplingDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/ShiftedXiPoisson/AnchoredOptimalSampling";
    private const string Stability = "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingStability";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The optimal ratios for shrinking anchored Nyman samples",
        H("Chebyshev extrema minimize the leading noise amplification"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("anchored-nyman-optimal-amplification"),
                DeclarationHandle.Create(Module + ".optimal_inverse_amplification"),
                H("Minimum amplification and all optimal depth sets"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/deboor2005divideddifferences"),
                    LibraryNoteRef.Create("D5/L/Estimation/nist2010interpolation")),
                Blocks(
                    Paragraph(Text(
                        "Write M for the fixed multiplicity bound, at least two, and a for "
                        + "cos((M − 1)π/M). The M − 1 positive optimal ratios are the shifted "
                        + "Chebyshev extrema (cos(jπ/M) − a)/(1 − a) for j = 0 through M − 2. "
                        + "Together with the anchor at zero, they minimize the leading maximum-norm "
                        + "amplification over all distinct positive ratios at most one. The minimum "
                        + "is binom(M, floor(M/2)) times 2^(M − 1)(1 − a)^M divided by the moment "
                        + "of order M. Every attaining design has exactly this set of positive ratios.")),
                    Paragraph(Text(
                        "For a degree-at-most-M polynomial with zero linear coefficient, "
                        + "subtract its value at zero and divide by X squared. Lagrange "
                        + "interpolation on the positive sites then recovers the degree-M coefficient. "
                        + "The corresponding weights at the positive sites are the barycentric "
                        + "weights divided by the squares of the depths. The anchor weight balances "
                        + "their sum. The shifted Chebyshev polynomial lies between −1 and 1 and "
                        + "has zero derivative at the anchor, so its leading coefficient bounds "
                        + "every design's full absolute row sum from below.")),
                    Paragraph(Text(
                        "At the listed extrema the readout values match the alternating signs "
                        + "of the positive-site weights. For the anchor, multiply the polynomial "
                        + "vanishing at the positive nodes by the linear factor that cancels its "
                        + "derivative at zero. Its leading coefficient gives the sign of the anchor "
                        + "weight and supplies equality. Any attaining design must saturate "
                        + "the Chebyshev bound at every positive site, fixing its set of depths.")),
                    Paragraph(Text(
                        "The result concerns fixed relative depths as their common scale tends "
                        + "to zero, a known finite support bound, and arbitrary signed errors "
                        + "measured in the original coefficient readings."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("anchored-nyman-scale-dependent-amplification"),
                DeclarationHandle.Create(Module + ".bestAnchoredAmplification_tendsto"),
                H("Optimal leading amplification for scale-dependent designs"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "At each scale 0 < t ≤ 1, take the infimum of the scaled inverse norm "
                        + "over all distinct positive depth ratios in (0, 1], with the anchor "
                        + "at zero and the support bound fixed. As the scale tends to zero, "
                        + "this infimum converges to the same constant as the optimal fixed "
                        + "design.")),
                    Paragraph(Text(
                        "The shifted Chebyshev polynomial has zero linear term, so the uniform "
                        + "polynomial lower bound applies to every design at sufficiently "
                        + "small scales, even near collisions. The fixed optimal design "
                        + "supplies the upper limit. The minimizing ratios at positive scales "
                        + "are a separate problem."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create(Stability))]));
}
