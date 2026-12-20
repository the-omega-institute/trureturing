using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class CauchyCornerSquareComparisonDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/Fourier/CauchyCornerSquareComparison.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Uniform trace-norm comparison for the equal-side Cauchy corner.",
        H("The rotated comparison on a Cauchy corner square"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cauchy-corner-square-comparison"),
                DeclarationHandle.Create(Module + "cauchy_corner_square_comparison"),
                H("Signed and logarithmic square comparisons"),
                StatementSource.FromAuthor(Disp(Statement())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The Cauchy operator S and the shifted Carleman comparator B act "
                        + "on the same complex Lebesgue L² space. Their kernels vanish "
                        + "outside (0, m) × (0, m). Here μ denotes Lebesgue measure and "
                        + "i denotes the complex unit used in scalar multiplication.")),
                    Paragraph(Text(
                        "The rotated Laplace representations for S and iB have the same "
                        + "spatial exponential. The modulus of the difference of their "
                        + "coefficients is bounded by 2ρat exp(−ρat), with ρ = 1/√2. "
                        + "Split the coefficient into two factors of equal modulus. "
                        + "The common squared feature integral is at most √2 because "
                        + "the spatial integral is bounded by 1/(2ρt). The composition "
                        + "formula and the Hilbert–Schmidt product inequality give the "
                        + "signed bound. The positive comparator trace formula and the "
                        + "reverse triangle inequality give the logarithmic bound.")),
                    Paragraph(Text(
                        "The square comparison appears in the square and compression "
                        + "subsection of "
                        + "https://github.com/the-omega-institute/trureturing-books/issues/10057#issuecomment-7642171826"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-corner-square-comparison-improved"),
                DeclarationHandle.Create(Module + "cauchy_corner_square_comparison_improved"),
                H("Explicit improvement of the uniform square bound"),
                StatementSource.FromAuthor(Disp(Statement(improved: true))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The same squared feature energy controls both factors. For "
                        + "0 < t ≤ 2/(ρa) it is bounded after spatial integration by "
                        + "a exp(−ρat), where ρ = 1/√2. For t > 2/(ρa), the triangle "
                        + "inequality bounds the coefficient by 2 exp(−ρat). Division "
                        + "by 2ρt on this tail improves the majorant there to "
                        + "(a/2) exp(−ρat). Integrating saves √2 exp(−2)/2.")),
                    Paragraph(Text(
                        "The Hilbert–Schmidt product inequality gives the full "
                        + "trace-norm distance bound. The exact comparator norm and "
                        + "reverse triangle inequality give the absolute logarithmic error, "
                        + "including at m = 0.")),
                    Paragraph(Text(
                        "The elementary estimate follows the upper-bound note for request "
                        + "https://github.com/the-omega-institute/trureturing-requests/issues/2022. "
                        + "The book proof gives the sine integral bound at "
                        + "https://github.com/the-omega-institute/trureturing-books/issues/10092#issuecomment-7647247132"))),
                DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula Statement(bool improved = false)
    {
        var a = F.Id("a");
        var m = F.Id("m");
        var h = F.Id("h");
        var k = F.Id("k");
        var t = F.Id("t");
        var d = F.Id("d");
        var reals = Seq(Mathbb, Grp(F.Id("R")));
        var measure = Seq(Mu, Times, Sp, Mu);
        var corner = Call("cornerKernel", a, m, m);
        var comparator = Call("carlemanKernel", a, m);
        var s = Call("integralKernelOp", Mu, corner, h);
        var b = Call("integralKernelOp", Mu, comparator, k);
        var difference = Seq(s, Minus, Call("smul", F.Id("i"), b));
        var root = Seq(Sqrt, Grp(D(2)));
        var bound = improved
            ? Multiply(root, Seq(Open, D(1), Minus,
                new Formula.Fraction(Call("exp", Seq(Minus, D(2))), D(2)), Close))
            : root;
        Formula[] end = improved ? [Sp, Land, Sp, bound, Lt, Sp, root, Close] : [Close];
        var value = Multiply(new Formula.Fraction(D(1), D(2)),
            Call("log", Seq(D(1), Plus, new Formula.Fraction(Multiply(D(2), m), a))));
        return Seq([Forall, Sp, a, Comma, m, Colon, reals, Comma, Sp,
            D(0), Lt, Sp, a, Implies, Sp, D(0), Le, Sp, m, Implies, Sp,
            Exists, Sp, h, Colon, Call("MemLp", corner, D(2), measure), Comma, Sp,
            Exists, Sp, k, Colon, Call("MemLp", comparator, D(2), measure), Comma, Sp,
            Exists, Sp, t, Colon, Call("IsTraceClass", s), Comma, Sp,
            Exists, Sp, d, Colon, Call("IsTraceClass", difference), Comma, Sp,
            Open, Call("traceNorm", difference, d), Le, Sp, bound, Sp, Land, Sp,
            Vert, Call("traceNorm", s, t), Minus, value, Vert, Le, Sp, bound, .. end]);
    }
}
