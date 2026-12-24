using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Factorization;

internal sealed class TotientSupportSumFibersDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/Factorization/TotientSupportSumFibers.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An injective subset construction gives common totients and large support-sum fibers.",
        H("Totient and prime-support sum fibers"),
        Blocks(
            Describe.Lean(DescribeId.Create("totientsupportsumfibers-upperprimes"),
                DeclarationHandle.Create(Prefix + "upperPrimes"), H("Upper half interval primes"),
                StatementSource.FromAuthor(Disp(UpperFormula())), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("These primes lie strictly above m and at most 2m."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("totientsupportsumfibers-commontotient"),
                DeclarationHandle.Create(Prefix + "commonTotient"), H("The common Euler totient"),
                StatementSource.FromAuthor(Disp(TotientFormula())), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a positive base B supported on primes at most m, every member of the family has this totient."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("totientsupportsumfibers-supportsum"),
                DeclarationHandle.Create(Prefix + "supportSum"), H("Distinct prime support sum"),
                StatementSource.FromAuthor(Disp(SumFormula())), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The sum ranges once over each prime divisor. Subtraction is natural."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("totientsupportsumfibers-exists-large-fiber"),
                DeclarationHandle.Create(Prefix + "exists_large_fiber"), H("A large simultaneous fiber"),
                StatementSource.FromAuthor(Disp(FiberFormula())), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Let Q be the primes at most m, R the upper-half primes, and P the primorial of m. For each subset A of R form n=(P times the product of p in A) times (B times the product of p-1 in R outside A). Each prime dividing p-1 belongs to Q, so the exact prime support is Q union A. Intersecting it with R recovers A. Euler's totient product gives the same commonTotient for every A. The primes 2 and 3 both divide n, and the support sum is below (2m)^2. The finite pigeonhole principle applied to the powerset then yields the stated cardinality and common sum."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("totientsupportsumfibers-le-commontotient"),
                DeclarationHandle.Create(Prefix + "le_commonTotient"), H("The base lower bound"),
                StatementSource.FromAuthor(Disp(BaseFormula())), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The totient of the primorial and each predecessor factor are positive. The lower bound holds for all natural B and m."))),
                DescribeRole.Theorem))));


    private static Formula UpperFormula()
    {
        var m = X("m");
        return All("m", Nats(), EqF(Call("upperPrimes", m),
            Diff(Call("primesLE", Mul(D(2), m)), Call("primesLE", m))));
    }

    private static Formula TotientFormula()
    {
        var b = X("B"); var m = X("m"); var p = X("p");
        return All("B", Nats(), All("m", Nats(), EqF(Call("commonTotient", b, m),
            Mul(Mul(b, Call("phi", Call("primorial", m))),
                ProdOver(p, Call("upperPrimes", m), Par(Sub(p, D(1))))))));
    }

    private static Formula SumFormula()
    {
        var n = X("n"); var p = X("p");
        return All("n", Nats(), EqF(Call("supportSum", n),
            SumOver(p, Call("primeFactors", n), Par(Sub(p, D(1))))));
    }

    private static Formula FiberFormula()
    {
        var b = X("B"); var m = X("m"); var k = X("K");
        var s = X("s"); var w = X("W"); var n = X("n");
        var bound = Pow(Par(Mul(D(2), m)), D(2));
        var hypotheses = And(LeF(D(3), m), And(LtF(D(0), b),
            And(Subset(Call("primeFactors", b), Call("primesLE", m)),
                LeF(Mul(bound, k), Pow(D(2), Call("card", Call("upperPrimes", m)))))));
        var witnesses = ForMembers("n", w, And(LeF(D(4), n), And(NotF(Call("Prime", n)),
            And(EqF(Call("phi", n), Call("commonTotient", b, m)), EqF(Call("supportSum", n), s)))));
        var conclusion = Some("s", Nats(), And(LtF(s, bound),
            Some("W", Call("Finset", Nats()), And(LeF(k, Call("card", w)), witnesses))));
        return All("B", Nats(), All("m", Nats(), All("K", Nats(), Imply(hypotheses, conclusion))));
    }

    private static Formula BaseFormula()
    {
        return All("B", Nats(), All("m", Nats(), LeF(X("B"), Call("commonTotient", X("B"), X("m")))));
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
    private static Formula LtF(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula Member(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.MemberOf, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(Par(a), FormulaLogicOperator.And, Par(b));
    private static Formula Imply(Formula a, Formula b) => new Formula.Logic(Par(a), FormulaLogicOperator.Implies, Par(b));
    private static Formula NotF(Formula a) => Seq(Neg, Sp, Par(a));
    private static Formula Mul(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);
    private static Formula Sub(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula Pow(Formula a, Formula b) => new Formula.Power(a, b);
    private static Formula Diff(Formula a, Formula b) => Seq(a, Sp, Setminus, Sp, b);
    private static Formula Subset(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.SubsetOf, b);
    private static Formula ForMembers(string name, Formula set, Formula body) =>
        All(name, Nats(), Imply(Member(X(name), set), body));
    private static Formula SumOver(Formula p, Formula set, Formula body) =>
        Seq(new Formula.Subscript(Sum, Seq(p, Sp, InMacro, Sp, set)), Sp, body);
    private static Formula ProdOver(Formula p, Formula set, Formula body) =>
        Seq(new Formula.Subscript(Prod, Seq(p, Sp, InMacro, Sp, set)), Sp, body);

}
