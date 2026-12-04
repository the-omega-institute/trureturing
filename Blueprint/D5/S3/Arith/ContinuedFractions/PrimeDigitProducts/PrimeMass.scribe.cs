using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.ContinuedFractions.PrimeDigitProducts;

internal sealed class PrimeDigitPrimeMassDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/PrimeMass";
    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Reals => Seq(Mathbb, Grp(F.Id("R")));

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);

    private static Formula FracOver(Formula denominator) => Seq(Frac, Grp(D(1)), Grp(denominator));

    private static Formula Typed(Formula name, Formula type) =>
        Seq(Open, name, Colon, Sp, type, Close);

    public DocumentDefinition Create()
    {
        var j = F.Id("j");
        var t = F.Id("t");
        var c = F.Id("C");
        var e = F.Id("E");
        var atTop = F.Id("atTop");
        var tj = Call("t", j);
        var pairSum = Call("Q", tj);
        var mass = Call("RealMass", Mu, Call("E", j));

        return DocumentDefinition.Create(ScribeNode.Create(
            "Prime-pair minorants for event masses",
            H("Prime-pair minorants for event masses"),
            Blocks(
                Describe.Lean(DescribeId.Create("not-summable-mass-of-prime-pair-cylinders"), DeclarationHandle.Create(Module + ".not_summable_mass_of_prime_pair_cylinders"),
                    H("Comparison with a divergent prime-pair minorant"),
                    StatementSource.FromAuthor(Disp(Seq(Forall, Sp, Typed(Omega, Seq(F.Id("Type"), Star)), Sp,
                    OpenBracket, Call("MeasurableSpace", Omega), CloseBracket, Sp,
                    Typed(Mu, Call("Measure", Omega)), Sp, Typed(e, Seq(Naturals, To, Sp, Call("Set", Omega))), Sp,
                    Typed(t, Seq(Naturals, To, Sp, Reals)), Sp, Typed(c, Reals), Comma, Sp,
                    Call("Tendsto", t, atTop, atTop), Land, Sp, D(0), Le, Sp, c, Land, Sp,
                    Call("Eventually", atTop, Seq(j, Mapsto, Sp, c, Cdot, Sp, pairSum, Le, Sp, mass)), Land, Sp,
                    Neg, Sp, Call("Summable", Seq(j, Mapsto, Sp, c, Cdot, Sp, Call("Lower", tj))),
                    Implies, Sp, Neg, Sp, Call("Summable", Seq(j, Mapsto, Sp, mass))))),
                    AssessedProvenance.FromRepo(),
                    Blocks(Paragraph(Text("RealMass(μ, A) is μ.real A, the conversion of μ(A) to a real value, which sends infinite measure to zero. The eventual bound uses the atTop filter on natural indices. For real u, Q(u) sums (qp)⁻² over primes q up to the natural floor of √u. For each q, the inner sum uses primes p up to the natural floor of 16(u/q), excluding the primes up to the natural floor of u/q. Lower(u) is log 2 divided by 256u log u, multiplied by the sum of 1/q over the same outer primes. The formulas use Lean’s real square root, logarithm and division and its natural floor."))),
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
