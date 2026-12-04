using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanCubicRootDisplacementDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cubic displacement from the quadratic Nyman balance",
        H("Cubic displacement from the quadratic Nyman balance"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("quadratic-integral-error"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanCubicRootDisplacement.quadratic_gap_integral_error"),
                H("Identify the cubic term in the actual integral balance"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For two ordered positive gaps, the centered remainder is R₂(a,u²) at a = 1−x. The normalized centered integral is 4/π times the integral of Q(u) R₂(a,u²) over u > 0, where Q(u) = u⁴/((u²+p²)(u²+q²))."
                    + " " + "Keeping the integral through its quadratic term at depth a = 1−x yields a difference from the full integral equal to the normalizer times the cubic contribution minus a nonnegative error."
                    + " " + "The stated quartic bound applies at x ≤ 1/2."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cubic-balance-limit"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanCubicRootDisplacement.cubic_gap_balance_limit"),
                H("Read the normalized cubic imbalance at an actual zero"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Along ordered gap paths with q tending to zero, take actual derivative zeros z in (0,1−q²) at a fixed order. The existence of an eligible zero forces the order to be odd, and the exact pole equals the integral there."
                    + " " + "Dividing the resulting imbalance by N K leaves the third remainder at unit depth."
                    + " " + "Partial fractions give K = 2(q⁵−p⁵)/(q²−p²) ≥ 2q³. The quartic error divided by K is bounded by a constant times q."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("unique-quadratic-root"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanCubicRootDisplacement.eventually_unique_quadratic_gap_root"),
                H("Existence and uniqueness for the quadratic truncation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "On the rescaled interval [c/2, 3c/2], the two-term balance has a uniform positive secant lower bound."
                    + " " + "The correction at the moving depth is uniformly Lipschitz and is multiplied by N tending to zero."
                    + " " + "The corrected balance is eventually continuous and strictly increasing, and its limiting values at the two ends have opposite signs. The root lies in the open interval and is unique on the closed interval."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cubic-root-displacement"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanCubicRootDisplacement.cubic_gap_root_displacement"),
                H("The signed displacement at the cubic gap scale"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The actual and truncated roots both tend to c in rescaled coordinates."
                    + " " + "The secant of the two-term balance tends to 2(k+2)c^(k+1), and the secant contribution of the quadratic correction tends to zero."
                    + " " + "At the rescaled actual zero, multiplying the pole imbalance by the rescaled root raised to k+2 gives the limit c^(k+2) C₃(1) after division by N K. Dividing by the positive limiting slope gives c C₃(1)/(2(k+2)) for the displacement on the scale λ N K."
                    + " " + "The theorem covers arbitrary eventually ordered paths with q tending to zero, for a fixed order and derivative zeros in (0,1−q²)."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanDepthRemainderComparison")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanCubicGapDefect")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanTruncatedBalanceDisplacement")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanVaryingEndpointThresholdCorrection"))
        ]));
}
