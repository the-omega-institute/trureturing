using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.ContinuedFractions.PrimeDigitProducts;

internal sealed class PrimeDigitUpperTailDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/UpperTail";
    private static Formula Reals => Seq(Mathbb, Grp(F.Id("R")));

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);

    private static Formula FracOver(Formula denominator) => Seq(Frac, Grp(D(1)), Grp(denominator));

    public DocumentDefinition Create()
    {
        var n = F.Id("n");
        var x = F.Id("x");
        var quotient = Seq(Frac, Grp(Call("S", n, x)), Grp(Call("A", n)));

        return DocumentDefinition.Create(ScribeNode.Create(
            "Fixed upper tail for the adjacent-product sum",
            H("Fixed upper tail for the adjacent-product sum"),
            Blocks(
                Describe.Lean(DescribeId.Create("literal-fixed-upper-tail"), DeclarationHandle.Create(Module + ".literal_fixed_upper_tail"),
                    H("Eventual tail with an explicit margin"),
                    StatementSource.FromAuthor(Disp(Call("Eventually", Seq(n, Mapsto, Sp, Call("Mass", Seq(OpenBrace, x, Bar, Sp,
                    D(4, 0, 0), Lt, Sp, quotient, CloseBrace)), Plus, Sp, Call("OfReal", FracOver(D(4))),
                    Lt, Sp, Call("Mass", Reals))))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("Eventually is atTop on natural indices. S(n, x) sums the first n adjacent prime-selected products and A(n) is the positive reference scale. Mass is restricted Lebesgue measure with values in the extended nonnegative reals, and OfReal is the coercion into that type."))),
                    DescribeRole.Theorem))));
    }
}
