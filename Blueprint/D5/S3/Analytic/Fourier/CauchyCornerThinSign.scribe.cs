using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class CauchyCornerThinSignDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sign of the first relative correction and relative trace-norm deficit for a thin Cauchy corner.",
        H("Relative trace-norm deficit of a thin Cauchy corner"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cauchy-corner-thin-coefficient-bounds"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/Fourier/CauchyCornerThinSign.cauchy_corner_thin_coefficient_bounds"),
                H("Magnitude of the negative correction"),
                StatementSource.FromAuthor(CoefficientStatement()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The first relative trace-norm coefficient is −B(θ). "
                        + "The cubic lower bound for sine and sin θ ≤ θ give "
                        + "θ² − sin² θ ≤ θ⁴/3, so the square-root term is at most θ²/3. "
                        + "The sine chord and π² ≤ 10 give sin² θ ≥ 2θ²/5. "
                        + "Together these bounds give a numerator of at least θ²/15. "
                        + "For the upper bound, use sin² θ ≤ θ² and nonnegativity of the square root. "
                        + "[Analytic sign and thin-side expansion](https://github.com/"
                        + "the-omega-institute/trureturing-books/issues/10078#issuecomment-7645398868)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-corner-thin-deficit"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/Fourier/CauchyCornerThinSign.cauchy_corner_thin_deficit"),
                H("Deficit for the full trace norm"),
                StatementSource.FromAuthor(DeficitStatement()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The kernel is 1/(1 − i(u + v)) on (0, r) × J. "
                        + "Its zero extension acts on complex Lebesgue L² of the real line. "
                        + "The square-integrability witness h defines the integral operator "
                        + "and t witnesses that the operator is trace class.")),
                    Paragraph(Text(
                        "For a finite longer width, the derivative of arctan is at least 1/2 "
                        + "on [0, ℓ], so ℓ/2 ≤ θ. The bounds arctan s ≤ s and arctan s ≤ π/2 "
                        + "give θ ≤ 8ℓ/5. The same angle bounds hold for the half-line. "
                        + "Consequently B(θ) lies between ℓ/120 and 2ℓ/5.")),
                    Paragraph(Text(
                        "The uniform first correction places the deficit within 4r² of rB(θ). "
                        + "The width condition makes 4r² at most rℓ/240, yielding the stated "
                        + "two-sided estimate and strict positivity. Joint estimates for "
                        + "comparable short sides require a separate bound."))),
                DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula CoefficientStatement()
    {
        var theta = F.Theta;
        var sinSquare = new Formula.Power(Call("sin", theta), D(2));
        var discriminant = Seq(new Formula.Power(theta, D(2)), Minus, sinSquare);
        var coefficient = new Formula.Fraction(
            Seq(sinSquare, Minus, Sqrt, Grp(new Formula.Fraction(discriminant, D(3)))),
            Multiply(D(4), theta));
        return Disp(Seq(D(0), Lt, Sp, theta, Sp, Le, Sp, new Formula.Fraction(Pi, D(2)),
            Implies, Sp, new Formula.Fraction(theta, new Formula.Number(60)), Le, Sp,
            coefficient, Sp, Le, Sp, new Formula.Fraction(theta, D(4))));
    }

    private static Formula DeficitStatement()
    {
        var r = F.Id("r");
        var s = F.Id("s");
        var j = F.Id("J");
        var theta = F.Theta;
        var ell = F.Ell;
        var h = F.Id("h");
        var t = F.Id("t");
        var reals = Seq(Mathbb, Grp(F.Id("R")));
        var kernel = Call("tailKernel", D(1), r, j);
        var op = Call("integralKernelOp", Mu, kernel, h);
        var trace = Call("traceNorm", op, t);
        var scale = Seq(Sqrt, Grp(Multiply(r, theta)));
        var finite = Seq(Exists, Sp, s, Colon, reals, Comma, Sp,
            r, Le, Sp, s, Sp, Land, Sp, j, Eq, Call("Ioo", D(0), s), Sp, Land, Sp,
            theta, Eq, Call("arctan", s), Sp, Land, Sp, ell, Eq, Call("min", s, D(1)));
        var half = Seq(j, Eq, Call("Ioi", D(0)), Sp, Land, Sp,
            theta, Eq, new Formula.Fraction(Pi, D(2)), Sp, Land, Sp, ell, Eq, D(1));
        return Disp(Seq(Forall, Sp, r, Colon, reals, Comma, Sp,
            Forall, Sp, j, Colon, Call("Set", reals), Comma, Sp,
            Forall, Sp, theta, Comma, Sp, ell, Colon, reals, Comma, Sp,
            D(0), Lt, Sp, r, Implies, Sp, r, Le, Sp, new Formula.Fraction(ell, new Formula.Number(960)), Implies, Sp,
            Open, Open, finite, Close, Sp, Lor, Sp, Open, half, Close, Close, Implies, Sp,
            Exists, Sp, h, Colon, Call("MemLp", kernel, D(2), Seq(Mu, Times, Sp, Mu)), Comma, Sp,
            Exists, Sp, t, Colon, Call("IsTraceClass", op), Comma, Sp,
            new Formula.Fraction(Multiply(r, ell), new Formula.Number(240)), Le, Sp,
            D(1), Minus, new Formula.Fraction(trace, scale), Sp, Le, Sp,
            new Formula.Fraction(Multiply(r, ell), D(2))));
    }
}
