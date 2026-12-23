using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.ContinuedFractions.PrimeDigitProducts;

internal sealed class PrimeDigitExcursionsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/Excursions";
    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Reals => Seq(Mathbb, Grp(F.Id("R")));

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);

    public DocumentDefinition Create()
    {
        var j = F.Id("j");
        var t = F.Id("t");
        var x = F.Id("x");
        var eventAtThreshold = Call("E", Call("t", j));

        return DocumentDefinition.Create(ScribeNode.Create(
            "Divergent masses and recurrent pair events",
            H("Divergent masses and recurrent pair events"),
            Blocks(
                Describe.Lean(DescribeId.Create("first-product-exceedance"), DeclarationHandle.Create(Module + ".firstProductExceedance"),
                    H("First-pair exceedance"),
                    StatementSource.FromAuthor(Disp(Seq(Forall, Sp, t, Colon, Sp, Reals, Comma, Sp,
                    Call("E", t), Eq, Sp, OpenBrace, x, InMacro, Sp, Reals, Sp, Bar, Sp,
                    D(0), Lt, Sp, x, Lt, Sp, D(1), Land, Sp, t, Lt, Sp, Call("X", D(0), x), CloseBrace))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("X(j, x) is the product of the prime-selected digits at zero-based indices j and j + 1, viewed as a real number in the inequality."))),
                    DescribeRole.Definition),
                Describe.Lean(DescribeId.Create("ae-gauss-product-frequently-of-mass-divergence"), DeclarationHandle.Create(Module + ".ae_gauss_product_frequently_of_mass_divergence"),
                    H("Recurrence along disjoint pairs"),
                    StatementSource.FromAuthor(Disp(Seq(Forall, Sp, t, Colon, Sp, Naturals, To, Sp, Reals, Comma, Sp,
                    Neg, Sp, Call("Summable", Seq(j, Mapsto, Sp, Call("RealMass", eventAtThreshold))),
                    Implies, Sp, Call("AlmostEverywhere", Mu, Seq(x, Mapsto, Sp,
                        Call("Frequently", Seq(j, Mapsto, Sp, Call("t", j), Lt, Sp,
                            Call("X", Seq(D(2), j), x)))))))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("RealMass is the real-valued evaluation of restricted Lebesgue measure μ. Frequently is the at-top filter on natural indices. The recurrence applies to blocks with first index 2j."))),
                    DescribeRole.Theorem))));
    }
}
