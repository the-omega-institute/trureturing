using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanFourthGapFixedTailDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The fourth-gap error estimate persists under fixed subcritical tails and shifts in order.",
        H("Fourth-gap estimate with fixed tail rates"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("fourth-gap-uniform-fixed-tail-error"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanFourthGapFixedTail.fourthGap_uniform_fixedTail_error"),
                H("Weighted error at shifted order"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix real exponents a, b and c and a finite list L of rates in [0, 1). "
                        + "For positive integer k, integer shift 0 ≤ i ≤ k, 0 ≤ r ≤ 1 and s ≥ 0, "
                        + "let λ = k(1 − r) and let B be the four rates r, exp(a/k), exp(b/k), exp(c/k). "
                        + "Write A for the tetrahedral probability average at a, b, c and −λ. "
                        + "There is a nonnegative constant C depending only on a, b, c and L. "
                        + "The difference between the order-(k − i) remainder on L followed by B, "
                        + "multiplied by (1 + s)/k³, and A/6 times the product of 1/(1 − t) over L "
                        + "has absolute value at most C(1 + i)/(k(1 + λ)).")),
                    Paragraph(Text(
                        "The cutoff k determines all four moving rates throughout the order shifts. "
                        + "The consecutive-order recurrence removes one exponential rate. "
                        + "The remaining three-rate term retains the geometric rate r, giving "
                        + "an order increment of at most a constant times k²/((1 + λ)(1 + s)). "
                        + "Summing i increments transfers the estimate at order k to order k − i.")),
                    Paragraph(Text(
                        "Prepending a fixed rate t gives a first-order recurrence with coefficient t. "
                        + "Its stationary comparison value divides by 1 − t. The starting discrepancy "
                        + "at order zero and the errors at earlier orders are bounded using the "
                        + "geometric sum and its first moment. Induction over L introduces one factor "
                        + "1/(1 − t) per rate and preserves both decays. The bound includes order zero "
                        + "and allows empty tails and repeated rates."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanFourthGapSpectralTransfer")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanFiniteGapMovingDepth")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanThreeGapSplitting")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanCriticalPairing")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanTwoGapFixedTail")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanFiniteScaleTail"))
        ]));
}
