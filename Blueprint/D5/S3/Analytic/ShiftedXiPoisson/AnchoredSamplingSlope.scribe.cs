using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class AnchoredSamplingSlopeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The normalized displacement of the optimal inner ratio increases with the sampling scale.",
        H("Sharp small-scale displacement of the optimal three-reading ratio"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("original-minimizer-sharp-slope"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingSlope.original_minimizer_sharp_slope"),
                H("Sharp slope of the optimal inner ratio"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For each 0 < t ≤ 1 take a minimizing pair (xₜ,yₜ) for the original inverse sampling cost. "
                        + "The three readings at depths 0, txₜ and tyₜ have a common absolute error bound, "
                        + "the multiplicity cap is three, and the feasible ratios satisfy 0 < xₜ < yₜ ≤ 1. "
                        + "The outer ratio equals one.")),
                    Paragraph(Text(
                        "The quotient q(t) = (xₜ−2/3)/t strictly increases throughout (0,1] and has right limit "
                        + "5/324 at zero. Consequently xₜ > 2/3+(5/324)t for every positive admissible scale. "
                        + "The right limit excludes every larger coefficient from a uniform linear lower bound.")),
                    Paragraph(Text(
                        "Set u=1−xₜ and s=√(1−txₜ). The threshold equality implies stationarity in the square-root coordinate. "
                        + "Subtracting the polynomial value at s from its value at one gives "
                        + "12(xₜ−2/3)=(1−s)(4−10u−u²s). Rationalization expresses q(t) as "
                        + "xₜ(4−10u−u²s)/[12(1+s)]. The optimal ratio increases with t, so u and s decrease, "
                        + "the positive numerator increases and the positive denominator decreases. "
                        + "A uniform bound on q first gives xₜ→2/3, and continuity of the explicit quotient gives the limit."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingRatioThreshold"))
        ]));
}
