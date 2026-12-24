using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class CauchyCornerThinCorrectionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Uniform first relative correction for the full trace norm of a thin Cauchy corner.",
        H("First correction for a thin Cauchy corner"),
        Blocks(Describe.Lean(
            DescribeId.Create("cauchy-corner-two-row-trace-norm"),
            DeclarationHandle.Create(
                "D5/S3/Analytic/Fourier/CauchyCornerThinCorrection.traceNorm_sq_two_rows"),
            H("Squared full trace norm"),
            StatementSource.FromAuthor(Statement()),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Let H be a complete complex Hilbert space. The two output vectors u are "
                    + "orthonormal and the two input vectors v are arbitrary. Write F for the sum "
                    + "of the rank-one maps x ↦ uⱼ⟨vⱼ,x⟩, and G for their input Gram matrix "
                    + "with entries ⟨vᵢ,vⱼ⟩.")),
                Paragraph(Text(
                    "The output isometry transports the positive square root of G to the "
                    + "absolute value of the adjoint of F. The full trace norm of F is the "
                    + "trace of that square root. The positive semidefinite matrix identity "
                    + "holds when the determinant is zero, including for zero input vectors. "
                    + "[Thin-side expansion](https://github.com/the-omega-institute/"
                    + "trureturing-books/issues/10057#issuecomment-7642171826)."))),
            DescribeRole.Theorem),
        Describe.Lean(
            DescribeId.Create("cauchy-corner-thin-correction"),
            DeclarationHandle.Create(
                "D5/S3/Analytic/Fourier/CauchyCornerThinCorrection.cauchy_corner_thin_correction"),
            H("Uniform first relative correction"),
            StatementSource.FromAuthor(CorrectionStatement()),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "On (0, r) × J the kernel is 1/(1 − i(x + y)), with zero extension "
                    + "to the complex Lebesgue L² space on the real line. The angle is arctan(s) "
                    + "for J = (0, s) with r ≤ s, and π/2 for the positive half-line.")),
                Paragraph(Text(
                    "The rank-two approximation uses the constant and linear terms of the "
                    + "kernel in x. Its normalized output rows are the constant and centered "
                    + "linear functions on (0, r). With conjugated input rows q and p, the "
                    + "moments are ‖q‖² = θ, ‖p‖² = (θ + sin θ cos θ)/2, and "
                    + "⟨q,p⟩ = −sin² θ/2 − i‖p‖².")),
                Paragraph(Text(
                    "The moment determinant is (θ² − sin² θ)/4. The two-row trace formula "
                    + "and square-root linearization give the first-order coefficient. "
                    + "The trace-ideal remainder controls the difference between the "
                    + "truncation and the zero-extended Cauchy operator."))),
            DescribeRole.Theorem),
        Describe.Lean(
            DescribeId.Create("cauchy-corner-thin-book-moments"),
            DeclarationHandle.Create(
                "D5/S3/Analytic/Fourier/CauchyCornerThinCorrection.cauchy_thin_book_moments"),
            H("Moments of the constant and linear kernel terms"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "For J = (0,s) or the positive half-line, use q(y) = (1 − iy)⁻¹ and "
                + "p(y) = iq(y)². Integrating |q|² gives the angle θ. Integrating |p|² gives "
                + "D = (θ + sin θ cos θ)/2. The integral of the conjugate of q times p "
                + "has real part −sin² θ/2 and imaginary part D. Both functions are square "
                + "integrable on J, their conjugated product is integrable, and the Gram "
                + "determinant is (θ² − sin² θ)/4."))),
            DescribeRole.Theorem))));

    private static Formula Statement()
    {
        var op = F.Id("F");
        var gram = F.Id("G");
        var fullNorm = Seq(new Formula.Norm(op), Underscore, Grp(D(1)));
        var trace = Seq(Operatorname, Grp(F.Id("tr")), Open, gram, Close);
        var determinant = Seq(Operatorname, Grp(F.Id("det")), Open, gram, Close);
        return Disp(Seq(new Formula.Power(fullNorm, D(2)), Eq, RealPart(trace),
            Plus, D(2), Seq(Sqrt, Grp(RealPart(determinant)))));
    }

    private static Formula RealPart(Formula value) =>
        Seq(Operatorname, Grp(F.Id("Re")), Open, value, Close);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula CorrectionStatement()
    {
        var r = F.Id("r");
        var s = F.Id("s");
        var j = F.Id("J");
        var theta = F.Id("q");
        var h = F.Id("h");
        var t = F.Id("t");
        var reals = Seq(Mathbb, Grp(F.Id("R")));
        var kernel = Call("tailKernel", D(1), r, j);
        var op = Call("integralKernelOp", Mu, kernel, h);
        var trace = Call("traceNorm", op, t);
        var scale = Seq(Sqrt, Grp(Multiply(r, theta)));
        var sinSquare = new Formula.Power(Call("sin", theta), D(2));
        var discriminant = Seq(new Formula.Power(theta, D(2)), Minus, sinSquare);
        var coefficient = new Formula.Fraction(
            Seq(Minus, sinSquare, Plus, Sqrt, Grp(new Formula.Fraction(discriminant, D(3)))),
            Multiply(D(4), theta));
        var finite = Seq(Exists, Sp, s, Colon, reals, Comma, Sp,
            r, Le, Sp, s, Sp, Land, Sp, j, Eq, Call("Ioo", D(0), s), Sp, Land, Sp,
            theta, Eq, Call("arctan", s));
        var half = Seq(j, Eq, Call("Ioi", D(0)), Sp, Land, Sp,
            theta, Eq, new Formula.Fraction(Pi, D(2)));
        return Disp(Seq(Forall, Sp, r, Colon, reals, Comma, Sp,
            Forall, Sp, j, Colon, Call("Set", reals), Comma, Sp,
            Forall, Sp, theta, Colon, reals, Comma, Sp,
            D(0), Lt, Sp, r, Implies, Sp, r, Le, Sp, new Formula.Fraction(D(1), D(2)), Implies, Sp,
            Open, Open, finite, Close, Sp, Lor, Sp, Open, half, Close, Close, Implies, Sp,
            Exists, Sp, h, Colon, Call("MemLp", kernel, D(2), Seq(Mu, Times, Sp, Mu)), Comma, Sp,
            Exists, Sp, t, Colon, Call("IsTraceClass", op), Comma, Sp,
            Lvert, Sp, new Formula.Fraction(trace, scale), Minus, D(1), Minus,
            Multiply(r, coefficient), Rvert, Le, Sp, Multiply(D(4), new Formula.Power(r, D(2)))));
    }
}
