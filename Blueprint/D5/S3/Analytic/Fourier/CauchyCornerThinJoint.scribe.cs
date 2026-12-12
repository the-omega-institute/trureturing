using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class CauchyCornerThinJointDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Joint quartic estimates and uniform thin-side deficit for the full Cauchy trace norm.",
        H("Joint thin-side Cauchy trace-norm estimates"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cauchy-corner-thin-joint"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/Fourier/CauchyCornerThinJoint.cauchy_corner_thin_joint"),
                H("Quartic and mixed errors for finite sides"),
                StatementSource.FromAuthor(JointStatement()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For finite sides, δ = r + s, E₀ = √(r arctan s), and n is the full trace "
                        + "norm of the zero-extended kernel 1/(1 − i(u + v)) on (0, r) × (0, s) "
                        + "acting on complex Lebesgue L². "
                        + "The operator is defined by its square-integrability witness and has a "
                        + "trace-class witness.")),
                    Paragraph(Text(
                        "On each side write q(u) = (1 − iu)⁻¹ and g(u) = u q(u)². "
                        + "The two rank-one kernels q(u)q(v) and −g(u)g(v) approximate the full operator. "
                        + "The residual is the original operator multiplied on each side by the "
                        + "square of the supported coordinate times q. Its trace norm is at most "
                        + "r²s²n by the trace-ideal inequality.")),
                    Paragraph(Text(
                        "The exact two-row Gram formula uses the determinant of each pair (q, g). "
                        + "The scalar moment estimates give the quartic and mixed errors after "
                        + "division by E₀. Multiplication by √(arctan s / s) gives the second normalization. "
                        + "[Reviewed joint estimate](https://github.com/the-omega-institute/"
                        + "trureturing-books/issues/10078#issuecomment-7651671744)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-corner-thin-uniform-deficit"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/Fourier/CauchyCornerThinJoint.cauchy_corner_thin_uniform_deficit"),
                H("Uniform relative deficit"),
                StatementSource.FromAuthor(DeficitStatement()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For J = (0, s) and r ≤ s, take θ = arctan s and ℓ = min(s, 1). "
                        + "For J = (0, ∞), take θ = π/2 and ℓ = 1. The normalized kernel "
                        + "has the same form on (0, r) × J, with E₀ = √(rθ). "
                        + "Its full trace norm n uses the square-integrability and trace-class witnesses.")),
                    Paragraph(Text(
                        "When s ≤ 1/20, the mixed error is at most r(r + s)/12. The resulting "
                        + "deficit interval lies inside the uniform interval since s ≤ r + s ≤ 2s. "
                        + "When s ≥ 1/20, r ≤ 1/19200 implies r ≤ ℓ/960, so the separated deficit "
                        + "theorem applies. Its half-line branch applies directly."))),
                DescribeRole.Theorem))));

    private static Formula Sq(Formula x) => new Formula.Power(x, D(2));
    private static Formula Abs(Formula x) =>
        new Formula.FunctionCall(FormulaIdentifier.Create("abs"), [x]);

    private static Formula JointStatement()
    {
        var r = F.Id("r");
        var s = F.Id("s");
        var delta = F.DeltaLower;
        var n = F.Id("n");
        var e = F.Id("E");
        var e0 = new Formula.Subscript(e, D(0));
        var rs = Multiply(r, s);
        var delta4 = new Formula.Power(delta, D(4));
        var centered = Abs(Seq(new Formula.Fraction(n, e0), Minus, Grp(Seq(D(1), Minus,
            new Formula.Fraction(Multiply(r, delta), D(6))))));
        var geometric = Abs(Seq(new Formula.Fraction(n, Seq(Sqrt, Grp(rs))), Minus,
            Grp(Seq(D(1), Minus, new Formula.Fraction(Seq(Sq(r), Plus, rs, Plus, Sq(s)), D(6))))));
        return Disp(Seq(D(0), Lt, Sp, r, Le, Sp, s, Comma, Sp, delta, Le, Sp,
            new Formula.Fraction(D(1), D(2)), Implies, Sp,
            centered, Le, Sp, Multiply(D(2), delta4), Sp, Land, Sp,
            centered, Le, Sp, Multiply(Multiply(D(7), r), new Formula.Power(delta, D(3))), Sp, Land, Sp,
            geometric, Le, Sp, Multiply(D(3), delta4)));
    }

    private static Formula DeficitStatement()
    {
        var r = F.Id("r");
        var n = F.Id("n");
        var e0 = new Formula.Subscript(F.Id("E"), D(0));
        var rell = Multiply(r, F.Ell);
        return Disp(Seq(D(0), Lt, Sp, r, Le, Sp, new Formula.Fraction(D(1), new Formula.Number(19200)),
            Implies, Sp, new Formula.Fraction(rell, new Formula.Number(240)), Le, Sp,
            D(1), Minus, new Formula.Fraction(n, e0), Le, Sp, new Formula.Fraction(rell, D(2))));
    }
}
