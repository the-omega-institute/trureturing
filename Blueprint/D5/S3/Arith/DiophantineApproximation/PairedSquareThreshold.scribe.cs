using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.DiophantineApproximation;

internal sealed class PairedSquareThresholdDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Arith/DiophantineApproximation/PairedSquareThreshold.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Paired squared threshold observations give an exact interval of integer thresholds and certify a strict ratio interval with a unimodular denominator bound.",
        H("Paired squared thresholds and ratio bounds"),
        Blocks(
            Describe.Lean(DescribeId.Create("paired-square-threshold-realization"),
                DeclarationHandle.Create(Owner + "realization_iff"), H("Exact integer threshold interval"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("A row has integer coefficients l, j, k, a positive integer scale, and squared length N = l² + j² + k². Its two tests compare the scaled squares of lx + jy ± kz with Nm. The shared integers z and m satisfy z² ≤ m. Both tests must either strictly exceed the threshold or both be at most the threshold. Each open row requires scale times k² at most N. A zero-length row is always closed, so prescribing it to be open makes the pattern infeasible.")),
                    Paragraph(Text("The normalized planar score is scale times (lx + jy)² divided by max(1, N). Zero-length rows have score zero. In an open row the smaller of the two magnitudes exceeds the threshold after scaling and squaring. It is the absolute difference of the magnitudes of lx + jy and kz. The bound on the third term forces the planar magnitude itself to exceed the threshold. Averaging the squares in a closed row gives the weak planar upper bound. Both reduced tests are realized simultaneously by z = 0.")),
                    Paragraph(Text("For finitely many rows, the smallest nonnegative integer covering all closed scores is the maximum of zero and their ceilings. A fixed integer m is feasible exactly when it is at least this lower endpoint and strictly below each open score. Some integer threshold is feasible precisely when the lower endpoint itself passes the open tests. Empty families use lower endpoint zero."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("paired-square-threshold-coordinate-bound"),
                DeclarationHandle.Create(Owner + "coordinate_bound"), H("Strict ratio interval and unimodular denominator bound"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Select three comparisons, each from an open row to a closed row of the observed pattern. The difference of the projected scores after clearing their positive denominators is strictly positive. A comparison using reflected rows with the same scale and third coefficient and with lj > 0 forces xy > 0.")),
                    Paragraph(Text("The other two comparisons come with factor identities for their cleared quadratic differences at all integer planar coordinates. Each linear cofactor has nonnegative coefficients with positive sum. At (|x|, |y|) the cofactors are positive, so the other factors give c|x| < d|y| and f|y| < e|x|. With d and f positive this is c/d < |y|/|x| < e/f.")),
                    Paragraph(Text("When de − cf = 1, each integral cross difference is at least one. The sum of the lower cross difference multiplied by f and the upper cross difference multiplied by d equals |x|. Every actual realization therefore has |x| ≥ d + f."))),
                DescribeRole.Theorem)),
        []));
}
