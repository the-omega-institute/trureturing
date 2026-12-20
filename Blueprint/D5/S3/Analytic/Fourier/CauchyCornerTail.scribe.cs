using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class CauchyCornerTailDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/Fourier/CauchyCornerTail.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Trace-norm bound for a Cauchy corner with an unbounded input tail.",
        H("Cauchy corners on measurable tails"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("tail-kernel"),
                DeclarationHandle.Create(Module + "tailKernel"),
                H("Zero-extended Cauchy kernel"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The kernel is the reciprocal of a − i(u + v) on (0, m) × J. "
                    + "It vanishes outside that set, including when m = 0 or J is empty."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("cauchy-corner-tail-trace"),
                DeclarationHandle.Create(Module + "cauchy_corner_tail_trace"),
                H("Trace-norm estimate for a measurable input tail"),
                StatementSource.FromAuthor(Disp(Bound())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Here μ is Lebesgue measure on the real line. The witnesses certify "
                        + "square integrability for μ × μ and trace class for the integral "
                        + "operator on complex Lebesgue L². The bound is on its full trace norm "
                        + "and applies even when J is unbounded or has infinite measure.")),
                    Paragraph(Text(
                        "On the support, the squared kernel modulus is bounded by the reciprocal "
                        + "of a² + v². For the factorization, split the rotated Laplace exponent "
                        + "at the input threshold N and assign the positive-time weights w^(−1/4) "
                        + "and w^(1/4) to the output and input factors. The weights cancel in the "
                        + "product integral, which recovers the exact Cauchy kernel. With "
                        + "ρ = 1/√2 and d = ρ(a + N), the Gamma integral at one half gives "
                        + "H = √π/√d. The squared factor energies are at most mH and H/(2ρ). "
                        + "The latter uses the integral over the whole spatial tail (N, ∞). "
                        + "The Hilbert–Schmidt product inequality gives the stated bound.")),
                    Paragraph(Text(
                        "The rotated integral and the longer-side estimate come from "
                        + "https://github.com/the-omega-institute/trureturing-books/issues/10057#issuecomment-7642171826"))),
                DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula Root(Formula argument) => Seq(Sqrt, Grp(argument));

    private static Formula Bound()
    {
        var a = F.Id("a");
        var m = F.Id("m");
        var n = F.Id("N");
        var set = F.Id("J");
        var h = F.Id("h");
        var t = F.Id("t");
        var reals = Seq(Mathbb, Grp(F.Id("R")));
        var kernel = Call("tailKernel", a, m, set);
        var op = Call("integralKernelOp", Mu, kernel, h);
        var bound = Multiply(Root(Pi), Root(new Formula.Fraction(m, Seq(a, Plus, n))));
        return Seq(Forall, Sp, a, Comma, m, Comma, n, Colon, reals, Comma, Sp,
            Forall, Sp, set, Colon, Call("Set", reals), Comma, Sp,
            D(0), Lt, Sp, a, Implies, Sp, D(0), Le, Sp, m, Implies, Sp, D(0), Le, Sp, n, Implies, Sp,
            Call("MeasurableSet", set), Implies, Sp,
            new Formula.Relation(set, FormulaRelationOperator.SubsetOf, Call("Ioi", n)), Implies, Sp,
            Exists, Sp, h, Colon, Call("MemLp", kernel, D(2), Seq(Mu, Times, Sp, Mu)), Comma, Sp,
            Exists, Sp, t, Colon, Call("IsTraceClass", op), Comma, Sp,
            new Formula.Relation(Call("traceNorm", op, t), FormulaRelationOperator.LessThanOrEqual, bound));
    }
}
