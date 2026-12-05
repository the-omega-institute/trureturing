using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanCriticalPairingDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/ShiftedXiPoisson/NymanCriticalPairing";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Adjacent pairing at the critical finite-gap radius",
        H("Adjacent pairing at the critical finite-gap radius"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("finite-gap-series-critical-pairing"),
                DeclarationHandle.Create(Module + ".finite_gap_series_critical_pairing"),
                H("Maximal multiplicities determine the critical residual and paired limit"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For positive depth a and a nonempty finite real gap vector of length L, "
                        + "the depth rates are two copies of 1 followed by m copies of 1/a. "
                        + "The gap rates are the squared coordinates. Suppose their respective "
                        + "maxima b and v satisfy bv = 1. In the Lean statement d+1 and g+1 count "
                        + "the copies of b and v. Each lower rate r on the depth side contributes "
                        + "a factor (1−r/b)⁻¹ to P_D, and each lower rate r on the gap side contributes "
                        + "(1−r/v)⁻¹ to P_G. Repeated lower rates contribute repeatedly.")),
                    Paragraph(Text(
                        "If Aₖ is the integrated residual after k adjacent pairs, then "
                        + "Aₖ/k^(d+g) tends to C = a^(−m)b^L P_D P_G/(√b d! g!), "
                        + "which is strictly positive. The paired partial sums are A₀−Aₖ. "
                        + "They tend to A₀−C when d = g = 0 and to −∞ when d+g > 0. "
                        + "The simple depth maximum occurs precisely when m = 1 and 0 < a < 1.")),
                    Paragraph(Text(
                        "For one maximal normalized rate, summability of the smaller-rate "
                        + "remainders gives the limiting resolvent. Prepending another unit rate "
                        + "adds a cumulative sum and an order-independent correction. Dividing "
                        + "by the next binomial weight preserves the limit and yields a uniform "
                        + "bound. The gap remainder has the same reciprocal-product recurrence, "
                        + "starting from the product Laplace transform. At bv = 1 the two "
                        + "exponential factors cancel inside the integral. The pointwise "
                        + "limits and the common integrable bound give the normalized integral "
                        + "limit. The remaining integral equals the difference of the first "
                        + "two Cauchy profile moments after scaling by √b."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanFiniteGapSeries")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanHigherGapCorrections")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanZeroDepthResolventCorrection"))
        ]));
}
