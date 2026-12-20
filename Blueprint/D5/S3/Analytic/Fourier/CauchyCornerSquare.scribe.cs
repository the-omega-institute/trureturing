using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class CauchyCornerSquareDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/Fourier/CauchyCornerSquare.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Positive shifted Carleman square and its exact trace norm.",
        H("The positive comparator for a Cauchy corner square"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("carleman-kernel"),
                DeclarationHandle.Create(Module + "carlemanKernel"),
                H("Zero-extended shifted Carleman kernel"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The kernel takes the real value 1/(a + u + v), viewed as a complex number, "
                    + "on (0, m) × (0, m) and vanishes outside this square."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("carleman-square-trace"),
                DeclarationHandle.Create(Module + "carleman_square_trace"),
                H("Positivity and trace norm of the shifted Carleman square"),
                StatementSource.FromAuthor(Disp(Statement())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Here μ is Lebesgue measure on the real line. The witnesses certify "
                        + "square integrability for μ × μ and trace class for the integral "
                        + "operator on complex Lebesgue L². The formula uses its full trace norm "
                        + "and includes the empty square m = 0.")),
                    Paragraph(Text(
                        "On positive times t and spatial inputs u in (0, m), use the real "
                        + "Laplace feature exp(−(a/2 + u)t). Extend it by zero on the full "
                        + "product space. The Gram identity gives the comparator as A* A "
                        + "for the feature operator A. Its trace is the squared feature "
                        + "energy. Integrating in time gives (a + 2u)⁻¹, whose integral "
                        + "over (0, m) gives the logarithm. Positivity identifies the full "
                        + "trace norm with the real part of the trace.")),
                    Paragraph(Text(
                        "The positive comparator and its exact trace are in the square "
                        + "and compression subsection of "
                        + "https://github.com/the-omega-institute/trureturing-books/issues/10057#issuecomment-7642171826"))),
                DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula Statement()
    {
        var a = F.Id("a");
        var m = F.Id("m");
        var h = F.Id("h");
        var t = F.Id("t");
        var reals = Seq(Mathbb, Grp(F.Id("R")));
        var kernel = Call("carlemanKernel", a, m);
        var op = Call("integralKernelOp", Mu, kernel, h);
        var value = Multiply(new Formula.Fraction(D(1), D(2)),
            Call("log", Seq(D(1), Plus, new Formula.Fraction(Multiply(D(2), m), a))));
        return Seq(Forall, Sp, a, Comma, m, Colon, reals, Comma, Sp,
            D(0), Lt, Sp, a, Implies, Sp, D(0), Le, Sp, m, Implies, Sp,
            Exists, Sp, h, Colon, Call("MemLp", kernel, D(2), Seq(Mu, Times, Sp, Mu)), Comma, Sp,
            Exists, Sp, t, Colon, Call("IsTraceClass", op), Comma, Sp,
            Open, D(0), Le, Sp, op, Sp, Land, Sp,
            new Formula.Relation(Call("traceNorm", op, t), FormulaRelationOperator.Equal, value),
            Close);
    }
}
