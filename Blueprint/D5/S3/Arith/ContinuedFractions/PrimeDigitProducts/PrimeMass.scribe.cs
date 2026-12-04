using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.ContinuedFractions.PrimeDigitProducts;

internal sealed class PrimeDigitPrimeMassDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/PrimeMass";
    private static Formula Reals => Seq(Mathbb, Grp(F.Id("R")));

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);

    private static Formula FracOver(Formula denominator) => Seq(Frac, Grp(D(1)), Grp(denominator));

    public DocumentDefinition Create()
    {
        var j = F.Id("j");
        var t = F.Id("t");
        var c = F.Id("c");
        var tj = Call("t", j);
        var pairSum = Call("Q", tj);
        var mass = Call("Mass", j);

        return DocumentDefinition.Create(ScribeNode.Create(
            "Prime-pair minorants for event masses",
            H("Prime-pair minorants for event masses"),
            Blocks(
                Describe.Lean(DescribeId.Create("not-summable-mass-of-prime-pair-cylinders"), DeclarationHandle.Create(Module + ".not_summable_mass_of_prime_pair_cylinders"),
                    H("Comparison with a divergent prime-pair minorant"),
                    StatementSource.FromAuthor(Disp(Seq(Call("TendsUp", t), Land, Sp, D(0), Le, Sp, c, Land, Sp,
                    Call("Eventually", Seq(j, Mapsto, Sp, c, Cdot, Sp, pairSum, Le, Sp, mass)), Land, Sp,
                    Neg, Sp, Call("Summable", Seq(j, Mapsto, Sp, c, Cdot, Sp, Call("Lower", tj))),
                    Implies, Sp, Neg, Sp, Call("Summable", Seq(j, Mapsto, Sp, mass))))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("For any measurable space, measure and sequence of subsets E(j), Mass(j) is the real-valued measure of E(j). The real sequence t tends to +∞, c is real, and Eventually is atTop on natural indices. Q(u) sums (qp)⁻² over primes q up to the natural floor of √u and primes p in (u/q, 16u/q] for u ≥ 0. Lower(u) is log 2 divided by 256u log u, multiplied by the sum of 1/q over the same outer primes."))),
                    DescribeRole.Theorem),
                Describe.Lean(DescribeId.Create("first-product-exceedance-prime-pair-lower"), DeclarationHandle.Create(Module + ".firstProductExceedance_prime_pair_lower"),
                    H("Lower bound for the actual exceedance set"),
                    StatementSource.FromAuthor(Disp(Seq(Forall, Sp, t, InMacro, Sp, Reals, Comma, Sp, D(0), Le, Sp, t,
                    Implies, Sp, FracOver(D(8)), Cdot, Sp, Call("Q", t), Le, Sp, Call("RealMass", Call("E", t))))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("E(t) consists of the points in (0, 1) whose first adjacent prime-selected product is strictly greater than t. RealMass is real-valued restricted Lebesgue measure. The strict lower endpoint for p ensures qp > t."))),
                    DescribeRole.Theorem))));
    }
}
