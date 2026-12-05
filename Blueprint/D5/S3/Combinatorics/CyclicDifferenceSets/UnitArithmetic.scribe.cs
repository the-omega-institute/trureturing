using StrataLint.Scribe;
using F = StrataLint.Scribe.FormulaDsl;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.CyclicDifferenceSets;

internal sealed class UnitArithmeticDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/CyclicDifferenceSets/UnitArithmetic";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Prime support of the cyclic modulus.",
        H("Prime support of the cyclic modulus"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cyclic-modulus-prime-support"),
                DeclarationHandle.Create(Module + ".prime_sum_bound_of_middle_support"),
                H("Prime support of the cyclic modulus"),
                StatementSource.FromAuthor(Statement()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("SupportSize(q) is the number r of distinct primes dividing v = q² + q + 1. UnionBound(q) denotes (q + 1)S + (r − S)√q, with S the sum of the reciprocals of those primes.")),
                    Paragraph(Text("Each prime divisor other than 3 is 1 modulo 3 because q has multiplicative order three modulo that prime. The smallest eligible primes bound the reciprocal sum from above and the product from below. For r = 2 through 9, the sufficient lower bounds on q are 10, 30, 92, 400, 2400, 15000, 1297, and 1297. The orders below those bounds for r = 2, 3, and 4 are checked by exact prime support. The only exception among even q ≥ 8 is q = 16.")),
                    Paragraph(Text("For r ≥ 10, the product of (p − 1)⁴/p³ over the first ten eligible primes exceeds 16¹⁰. Each subsequent factor is at least 16. The comparison (q + 1)/√q > v to the power 1/4 then makes the inclusion–exclusion lower bound positive."))),
                DescribeRole.Theorem))));

    private static Formula Statement()
    {
        var q = F.Id("q");
        return Disp(Seq(Bind(Forall, "q", Naturals), Call("Even", q), Sp, Land, Sp, D(8), Sp, Le, Sp, q,
            Sp, Land, Sp, D(2), Sp, Le, Sp, Call("SupportSize", q), Sp, Land, Sp,
            Call("SupportSize", q), Sp, Le, Sp, D(9), Sp, Rightarrow, Sp,
            q, Sp, Eq, Sp, D(1, 6), Sp, Lor, Sp, Call("UnionBound", q), Sp, Lt, Sp,
            q, Sp, Plus, Sp, D(1)));
    }

    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Bind(Formula quantifier, string name, Formula type) =>
        Seq(quantifier, Sp, F.Id(name), Sp, InMacro, Sp, type, Comma, Sp);

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);

}
