using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanOddGridMonotoneDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Order of finite Nyman sampling thresholds",
        H("Successive odd grid sizes"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("odd-grid-successor-threshold-order"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanOddGridMonotone.threshold_successor_order"),
                H("Strict decrease and the half-depth bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let bₙ be the unique interior zero of the order-n derivative of the Nyman "
                        + "kernel for positive even n. The thresholds satisfy 1/2 < bₙ₊₂ < bₙ. "
                        + "They are the cutoffs for n+1 and n+3 distinct positive nodes when the last "
                        + "depth is prescribed in (0,1) and all earlier nodes can vary.")),
                    Paragraph(Text(
                        "At fixed depth b, normalize the even derivative of order 2k by b raised to "
                        + "2k+2 divided by (2k)!. The pole contribution is affine in k. The remaining "
                        + "contribution is subtracted and is the k-th moment of "
                        + "(b/(1+u²−b))² for a positive measure. Convexity of these moments bounds "
                        + "the value at k by the secant through 0 and k+1. The derivative of order "
                        + "zero is strictly positive. If the derivative at order 2k vanishes, "
                        + "this secant comparison makes the derivative at order 2k+2 negative. "
                        + "Strict decrease in b puts its zero to the left.")),
                    Paragraph(Text(
                        "For 0 < b ≤ 1/2, the ratio b/(1+u²−b) is at most one. The "
                        + "moment is bounded by a multiple of the integral of (1+u²)⁻¹. "
                        + "The normalized even derivative stays positive there, so each "
                        + "positive even order places its zero strictly above one half."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanOddGridAsymptotic")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanOddLastDepth"))
        ]));
}
