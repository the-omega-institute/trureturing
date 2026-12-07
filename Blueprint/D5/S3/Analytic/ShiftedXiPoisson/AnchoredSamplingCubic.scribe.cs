using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class AnchoredSamplingCubicDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The optimal inner ratio has a sharp cubic lower bound throughout the full scale range.",
        H("Sharp cubic displacement of the optimal three-reading ratio"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("original-minimizer-sharp-cubic"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingCubic.original_minimizer_sharp_cubic"),
                H("Sharp cubic displacement for the original inverse norm"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For each 0 < t ≤ 1, choose a minimizing pair (xₜ,yₜ) for the original inverse sampling norm. "
                        + "The three readings at depths 0, txₜ and tyₜ have a common absolute tolerance, "
                        + "the multiplicity cap is three, and the feasible ratios satisfy 0 < xₜ < yₜ ≤ 1.")),
                    Paragraph(Text(
                        "The quotient R(t) = [xₜ−2/3−(5/324)t−(199/23328)t²]/t³ strictly increases on (0,1] "
                        + "and tends to 24479/5038848 as t tends to zero from the right. For every admissible scale, "
                        + "xₜ > 2/3 + (5/324)t + (199/23328)t² + (24479/5038848)t³. "
                        + "With the preceding terms fixed, the right limit makes 24479/5038848 the greatest uniform coefficient.")),
                    Paragraph(Text(
                        "Write d=xₜ−2/3, q=d/t, s=√(1−txₜ), N(x)=x²(x²+8x−5), and "
                        + "P(d)=140/27+(41/3)d+(32/3)d²+d³. If Q(t) is the quadratic displacement quotient, "
                        + "then R(t) equals (23/72)Q(t) + (10−d)q²/24 + P(d)q/[24(1+s)²] "
                        + "+ N(2/3)xₜ(3+s)/[96(1+s)³]. The polynomial P removes the apparent singularity "
                        + "in the divided difference of N, and (1−s)(1+s)=txₜ rationalizes the last term.")),
                    Paragraph(Text(
                        "In the slope formula, the product (10−d)xₜ increases on the optimizer's interval. "
                        + "Preserving this product proves that (10−d)q increases as s decreases, so (10−d)q² increases as well. "
                        + "The remaining factors preserve order, and the four terms extend to the right limit."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingQuadratic")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingScaleOrder"))
        ]));
}
