using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.ContinuedFractions.PrimeDigitProducts;

internal sealed class PrimeDigitMassDivergenceDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/MassDivergence";
    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Reals => Seq(Mathbb, Grp(F.Id("R")));

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);

    public DocumentDefinition Create()
    {
        var x = F.Id("x");
        var j = F.Id("j");
        var m = F.Id("m");
        var logLog = Seq(Log, Sp, Log, Sp, x);
        var threshold = Seq(Open, m, Plus, D(1), Close, Call("A", Seq(D(2), j, Plus, D(1))));

        return DocumentDefinition.Create(ScribeNode.Create(
            "Divergence at the reference scale",
            H("Divergence at the reference scale"),
            Blocks(
                Describe.Lean(DescribeId.Create("prime-reciprocal-bounds"), DeclarationHandle.Create(Module + ".primeReciprocal_bounds"),
                    H("Eventual reciprocal-prime bounds"),
                    StatementSource.FromAuthor(Disp(Call("Eventually", Seq(x, InMacro, Sp, Reals, Mapsto, Sp,
                    Frac, Grp(logLog), Grp(D(2)), Le, Sp, Call("P", x), Le, Sp, D(2), logLog)))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("P(x) sums 1/p over primes p at most the natural floor of x. The filter is atTop on the reals. The frozen second Mertens estimate supplies the two bounds."))),
                    DescribeRole.Theorem),
                Describe.Lean(DescribeId.Create("actual-gauss-product-mass-divergence"), DeclarationHandle.Create(Module + ".actual_gauss_product_mass_divergence"),
                    H("The reference-scale mass series diverges"),
                    StatementSource.FromAuthor(Disp(Seq(Forall, Sp, m, InMacro, Sp, Naturals, Comma, Sp,
                    Neg, Sp, Call("Summable", Seq(j, Mapsto, Sp, Call("RealMass", Call("E", threshold))))))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("RealMass(E(t)) is the real-valued restricted Lebesgue mass of the first-pair strict exceedance at threshold t. A is the positive reference scale."))),
                    DescribeRole.Theorem))));
    }
}
