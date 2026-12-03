using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class AnchoredSamplingScaleOrderDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Scale dependence of the three-point anchored Nyman optimum",
        H("The minimizing inner ratio at two positive scales"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("three-anchored-optima-strictly-ordered"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingScaleOrder.three_anchored_optima_strictly_ordered"),
                H("The minimizing inner ratio strictly increases with scale"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Take two scales 0 < s < t ≤ 1 and a minimizing ordered pair at each "
                        + "scale for the original inverse-matrix cost. Both outer ratios equal one. "
                        + "The inner ratio at s is strictly smaller than the inner ratio at t.")),
                    Paragraph(Text(
                        "At the outer ratio one, write F(t, x) for the norm scaled by πt³ after subtracting "
                        + "t²/2 and dividing by 8 − 2t. Then F(t, x) = "
                        + "(1 + √(1 − tx))/(x²(1 − x)) − t/(4x). Rationalizing the "
                        + "square roots gives F(t, x) − F(s, x) = −(t − s) times the sum "
                        + "1/[x(1 − x)(√(1 − sx) + √(1 − tx))] + 1/(4x). "
                        + "Write R for the sum of the two roots. For 2/3 ≤ x < 1, both roots are "
                        + "positive and R ≤ 2. Since R′ ≤ 0 and 4(2x − 1) > (1 − x)²R, the "
                        + "derivative of the displayed sum is strictly positive.")),
                    Paragraph(Text(
                        "Each minimum is attained in 2/3 < x < 1. A reversed order would "
                        + "contradict strict decrease of the cost difference together with both "
                        + "minimizing inequalities. Equal ratios would force both first "
                        + "derivatives to vanish, contrary to the negative derivative of the "
                        + "cost difference. The normalization is by a positive factor at each "
                        + "scale, and the argument includes t = 1."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingUniqueness")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredOptimalSampling")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingStability"))
        ]));
}
