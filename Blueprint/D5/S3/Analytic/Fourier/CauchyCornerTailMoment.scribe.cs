using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class CauchyCornerTailMomentDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact first squared spectral moment and signed-shift loss of the physical Cauchy tail.",
        H("First squared spectral moment of the Cauchy tail"),
        Blocks(Describe.Lean(
            DescribeId.Create("cauchy-corner-tail-first-squared-moment"),
            DeclarationHandle.Create(
                "D5/S3/Analytic/Fourier/CauchyCornerTailMoment.cauchy_corner_tail_first_squared_moment"),
            H("Exact moment, shift comparison and fourth-order bound"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Here μ is Lebesgue measure on the real line and the operator acts on complex "
                    + "Lebesgue L². The existing signed tailKernel is 1/(a − i(u + v)) on "
                    + "(0, m) × (N, ∞), extended by zero. The witness family follows from "
                    + "`CauchyCornerTailContinuity.cauchy_corner_tail_regularizer_trace_norm` "
                    + "with the two shifts equal. The positive square has a trace-class witness "
                    + "because the kernel operator is Hilbert–Schmidt.")),
                Paragraph(Text(
                    "`NullConeGravity.integralKernelOp_trace_star_mul` at a countable Hilbert "
                    + "basis identifies the trace with the integral of the squared kernel modulus. "
                    + "The denominator has squared modulus (u + v)² + a². Equal magnitudes "
                    + "give identical integrands. For increasing magnitudes the difference is "
                    + "strictly positive on (0, m) × (N, N + 1), which has positive measure "
                    + "when m > 0. At m = 0 the rectangle is empty and the moment is zero "
                    + "for every shift.")),
                Paragraph(Text(
                    "Translate v by u in the inner integral of (u + v) raised to power −2, −4 "
                    + "or −6. The inner values are (N + u) raised to power −1, −3 or −5, "
                    + "divided by 1, 3 or 5, respectively. Integrating over the finite width "
                    + "gives the logarithm and the two endpoint differences in the statement. "
                    + "Writing h = u + v, the pointwise remainder after the quadratic term "
                    + "is a⁴/[h⁴(h² + a²)], between zero and |a|⁴/h⁶. Integrate these two "
                    + "bounds to obtain the uniform estimate.")),
                Paragraph(Text(
                    "This is the first squared spectral moment used in Omega Unification, Appendix H. "
                    + "https://github.com/the-omega-institute/trureturing-books/issues/10057#issuecomment-7669874056 "
                    + "https://github.com/the-omega-institute/trureturing-requests/issues/2005#issuecomment-7669882692"))),
            DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula Abs(Formula x) => Seq(Bar, x, Bar);

    private static Formula Statement()
    {
        var m = F.Id("m");
        var n = F.Id("N");
        var a = F.Id("a");
        var c = F.Id("c");
        var h = F.Id("hK");
        var reals = Seq(Mathbb, Grp(F.Id("R")));
        var next = Seq(RowBreak, Grp());
        var let = Seq(Operatorname, Grp(F.Id("let")), Sp);
        var kernel = Call("tailKernel", a, m, Call("Ioi", n));
        var op = Call("D", a);
        var gram = Seq(new Formula.Power(op, Star), op);
        var witness = Call("isTraceClassStarMulSelfOfIsHilbertSchmidt",
            Call("integralKernelOpHilbertSchmidt", Mu, kernel, Call("hK", a)));
        var rect = Seq(Open, D(0), Comma, m, Close, Times, Sp, Open, n, Comma, Infty, Close);
        var sum = Seq(Open, F.Id("u"), Plus, F.Id("v"), Close);
        var density = new Formula.Fraction(D(1),
            Seq(new Formula.Power(sum, D(2)), Plus, new Formula.Power(a, D(2))));
        var baseline = Call("log", Seq(D(1), Plus, new Formula.Fraction(m, n)));
        Formula Coefficient(Formula power, Formula divisor) => new Formula.Fraction(
            Seq(new Formula.Power(n, Seq(Minus, power)), Minus,
                new Formula.Power(Seq(Open, n, Plus, m, Close), Seq(Minus, power))), divisor);
        var remainder = Seq(Call("E", a), Minus, baseline, Plus,
            new Formula.Power(a, D(2)), Coefficient(D(2), D(6)));
        return Seq(
            Begin, Grp(F.Id("gathered")),
            Forall, Sp, m, Comma, n, Colon, reals, Comma, Sp,
            D(0), Le, Sp, m, Implies, Sp, D(0), Lt, Sp, n, Implies, next,
            Exists, Sp, h, Colon, Open, Forall, Sp, a, Colon, reals, Comma, Sp,
            Call("MemLp", kernel, D(2), Seq(Mu, Times, Sp, Mu)), Close, Comma, next,
            let, op, Colon, Eq, Call("integralKernelOp", Mu, kernel, Call("hK", a)), Comma, next,
            let, Call("E", a), Colon, Eq, Re, Sp, Call("trace", gram, witness), Comma, next,
            Open, Forall, Sp, a, Comma, Sp, Call("E", a), Eq,
            new Formula.Subscript(Int, rect), density, Sp, F.Id("du"), Sp, F.Id("dv"),
            Close, Sp, Land, next,
            Open, Forall, Sp, a, Comma, c, Comma, Sp, Call("E", c), Lt, Call("E", a),
            Iff, Sp, D(0), Lt, m, Land, Sp, Abs(a), Lt, Abs(c), Close, Sp, Land, next,
            Open, Forall, Sp, a, Comma, c, Comma, Sp, Call("E", c), Eq, Call("E", a),
            Iff, Sp, m, Eq, D(0), Lor, Sp, Abs(a), Eq, Abs(c), Close, Sp, Land, next,
            Call("E", D(0)), Eq, baseline, Sp, Land, next,
            Open, Forall, Sp, a, Comma, Sp, let, F.Id("R"), Colon, Eq, remainder, Comma, Sp,
            D(0), Le, Sp, F.Id("R"), Land, Sp, F.Id("R"), Le, Sp,
            new Formula.Power(Abs(a), D(4)), Coefficient(D(4), D(2, 0)), Close,
            End, Grp(F.Id("gathered")));
    }
}
