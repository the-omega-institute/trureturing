using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class CauchyCornerFinitePartResidualDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A positive residual bound for the symmetric Cauchy corner finite part.",
        H("A lower bound for the residual of the symmetric Cauchy corner finite part"),
        Blocks(Describe.Lean(
            DescribeId.Create("cauchy-corner-finite-part-residual"),
            DeclarationHandle.Create(
                "D5/S3/Analytic/Fourier/CauchyCornerFinitePartResidual.cauchy_corner_finite_part_residual"),
            H("Closed-form lower bound and its leading asymptotic"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Let F(r) be the trace norm of the Cauchy corner with kernel "
                    + "1/(1 − i(x + y)) on (0, r) × (0, r), extended by zero on the real line, "
                    + "minus ½ log(1 + 2r). The lower bound is "
                    + "B(r) = ½[log 2 − arsinh(2r) + log(1 + 2r)].")),
                Paragraph(Text(
                    "For 0 ≤ r ≤ R, the finite-part increment theorem bounds F(R) − F(r) "
                    + "from below by the integral of 1/√(1 + 4x²) − 1/(1 + 2x) on [r, R]. A primitive "
                    + "is G(r) = ½[arsinh(2r) − log(1 + 2r)]. For every r ≥ 0, "
                    + "√(1 + 4r²) < 2 + 2r, so the quotient inside the logarithm for "
                    + "G(r) is strictly below 2 and B(r) is positive.")),
                Paragraph(Text(
                    "For r > 0, set t = 1/(2r). Then B(r) = H(t), where "
                    + "H(t) = ½ log(2(1 + t)/(1 + √(1 + t²))). "
                    + "Since H(0) = 0 and H′(0) = ½, G(R) tends to ½ log 2 as R tends "
                    + "to infinity, and rB(r) = H(t)/(2t) tends to ¼. Passing to the limit "
                    + "in the increment bound gives d − F(r) ≥ B(r). At r = 0, F(0) = 0 "
                    + "and B(0) = ½ log 2 give the improved lower endpoint for d.")),
                Paragraph(Text(
                    "The source-equivalence registration observes F(r) in the pointwise "
                    + "inequality. At r = 0 the readout F(r) + 3 makes the right-hand side "
                    + "at most √2 − 3 while B(0) is positive. The rate describes the lower "
                    + "bound B(r).")),
                Paragraph(Text("Proof source "
                    + "https://github.com/the-omega-institute/trureturing-books/issues/10092"))),
            DescribeRole.Theorem))));

    private static Formula Statement()
    {
        var d = F.Id("d");
        var r = F.Id("r");
        var fr = Seq(F.Id("F"), Open, r, Close);
        var br = Seq(F.Id("B"), Open, r, Close);
        var limit = Seq(Lim, Underscore, Grp(r, To, Infty), Sp);

        return Seq(Exists, Sp, d, Sp, InMacro, Sp, OpenBracket,
            Frac, Grp(Log, Sp, D(2)), Grp(D(2)), Comma, Sqrt, Grp(D(2)), CloseBracket,
            Comma, Quad, limit, fr, Eq, d, Comma, Quad,
            Open, Forall, Sp, r, Ge, D(0), Comma, Sp,
            D(0), Lt, br, Sp, Le, Sp, d, Minus, fr, Close, Comma, Quad,
            limit, r, Thin, br, Eq, Frac, Grp(D(1)), Grp(D(4)));
    }
}
