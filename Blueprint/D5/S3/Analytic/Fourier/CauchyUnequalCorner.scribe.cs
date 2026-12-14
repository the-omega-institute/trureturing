using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class CauchyUnequalCornerDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Full trace norm of a physical Cauchy corner with unequal sides.",
        H("Trace norm of an unequal Cauchy corner"),
        Blocks(Describe.Lean(
            DescribeId.Create("physical-cauchy-unequal-corner"),
            DeclarationHandle.Create(
                "D5/S3/Analytic/Fourier/CauchyUnequalCorner.unequal_corner_trace_moment_bounds"),
            H("Uniform logarithmic estimate and thin-side expansion"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "For positive regularizer a, put r = m/a where m is the finite shorter side. "
                    + "The other side is a finite L ≥ m or the positive half-line. Write θ = "
                    + "arctan(L/a) in the finite case and π/2 on the half-line. The zero-extended "
                    + "kernel 1/(a − i(x + y)) defines a trace-class operator in either "
                    + "orientation. The operator is zero when m is zero.")),
                Paragraph(Text(
                    "The trace norm minus log(1 + 2r)/2 lies between zero and "
                    + "√2(1 − exp(−2)/2) + √π√(m/(a + m)). That deviation is strictly positive "
                    + "for positive short width and zero at width zero. For 0 < r < 1, the trace norm "
                    + "divided by √(rθ) differs from "
                    + "one by at most r/(√3(1 − r)). For 0 < r ≤ 1/2, subtracting r times the "
                    + "coefficient defined by the normalized kernel moments B, D and Z leaves "
                    + "absolute error at most 4r². The first moment B equals θ, and the "
                    + "coefficient lies in [−θ/4, −θ/60] for θ > 0. For 0 < r ≤ θ/480 the ratio is "
                    + "below one by at least θr/120.")),
                Paragraph(Text(
                    "Positive affine dilation removes the regularizer. Transposing the "
                    + "kernel handles the reverse orientation. The normalized moment formula "
                    + "identifies the coefficient used in the unit-scale thin-side estimate. "
                    + "[Written theorem](https://github.com/the-omega-institute/"
                    + "trureturing-books/issues/10057#issuecomment-7642171826)."))),
            DescribeRole.Theorem))));
}
