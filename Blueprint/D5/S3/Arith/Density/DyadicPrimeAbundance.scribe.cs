using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Density;

internal sealed class DyadicPrimeAbundanceDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/Density/DyadicPrimeAbundance.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Arbitrarily large dyadic intervals contain at least three times their exponent many primes.",
        H("Dyadic prime abundance"),
        Blocks(
            Describe.Lean(DescribeId.Create("dyadicprimeabundance-dyadicprimes"),
                DeclarationHandle.Create(Prefix + "dyadicPrimes"), H("Primes in a dyadic interval"),
                StatementSource.FromAuthor(Disp(DyadicFormula())), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The finite set is the difference of the primes at most the two endpoints. Natural subtraction in the exponent gives the empty interval at j=0."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("dyadicprimeabundance-exists-large-dyadicprimes"),
                DeclarationHandle.Create(Prefix + "exists_large_dyadicPrimes"), H("Arbitrarily large exponents with many primes"),
                StatementSource.FromAuthor(Disp(AbundanceFormula())), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If all exponents beyond a threshold had fewer than 3j primes, telescoping the consecutive prime counts would bound the prime counting function at 2^j by a quadratic in j. Chebyshev.pi_ge gives 2^j at most j times that prime count plus j+1 for j at least one. A cubic polynomial is eventually smaller than 2^j, giving a contradiction."))),
                DescribeRole.Theorem))));


    private static Formula DyadicFormula()
    {
        var j = X("j");
        return All("j", Nats(), EqF(Call("dyadicPrimes", j),
            Diff(Call("primesLE", Pow(D(2), j)), Call("primesLE", Pow(D(2), Par(Sub(j, D(1))))))));
    }

    private static Formula AbundanceFormula()
    {
        var n = X("N"); var j = X("j");
        return All("N", Nats(), Some("j", Nats(),
            And(LeF(n, j), And(LeF(D(1), j), LeF(Mul(D(3), j), Call("card", Call("dyadicPrimes", j)))))));
    }


    private static Formula Nats() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula X(string name) => F.Id(name);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Some(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula Par(Formula value) => Seq(Open, value, Close);
    private static Formula EqF(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula LeF(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(Par(a), FormulaLogicOperator.And, Par(b));
    private static Formula Mul(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);
    private static Formula Sub(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula Pow(Formula a, Formula b) => new Formula.Power(a, b);
    private static Formula Diff(Formula a, Formula b) => Seq(a, Sp, Setminus, Sp, b);

}
