using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Factorization;

internal sealed class BelbachirSporadicTotientUnboundedDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/Factorization/BelbachirSporadicTotientUnbounded.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/EulerTotient/belbachir2026sporadictotient");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For every positive integer alpha the sporadic cardinalities are unbounded along positive multiples of alpha.",
        H("Belbachir, Ranjan and Singh Question 9.1"),
        Blocks(
            Describe.Lean(DescribeId.Create("belbachirsporadictotientunbounded-supportsumint"),
                DeclarationHandle.Create(Prefix + "supportSumInt"), H("The paper\u2019s prime totient sum"),
                StatementSource.FromAuthor(Disp(SumFormula())), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Equation (4) sums the integer casts of the totients of distinct prime divisors. The equality with the natural sum of p-1 follows from the prime totient formula."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("belbachirsporadictotientunbounded-matchedmodulus"),
                DeclarationHandle.Create(Prefix + "MatchedModulus"), H("Matched moduli"),
                StatementSource.FromAuthor(Disp(MatchedFormula())), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Theorem 4.2 specifies a modulus m at least 2, with phi(m)=alpha and c=-alpha times the prime totient sum of m."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("belbachirsporadictotientunbounded-f"),
                DeclarationHandle.Create(Prefix + "F"), H("The sporadic set"),
                StatementSource.FromAuthor(Disp(SetFormula())), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Theorem 4.4 excludes every composite solution of the form m times p with m a matched modulus, p prime and p not dividing m. Here n at least 4 and nonprime is precisely the composite condition."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("belbachirsporadictotientunbounded-result"),
                DeclarationHandle.Create(Prefix + "result"), H("Unbounded sporadic cardinalities at fixed alpha and gcd"),
                StatementSource.FromAuthor(Disp(ResultFormula())), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Fix a positive integer alpha and a natural bound K. Choose an exponent j with at least 3j primes in its dyadic interval and j-1 at least max(alpha,K,3). Since t<2^t for natural t, the lower endpoint m=2^(j-1) is at least 3 and alpha, and X=2^j is at least K. Use the base B=alpha X^2, whose prime factors are at most m. The subset construction gives a common totient V at least B and, since X^2 K<=X^3<=2^card(R), a finite fiber of at least K integers with common support sum s<X^2. Set c=V-alpha s. This is positive and divisible by alpha. Every member solves equation (4) and no positive c is matched. The fixed gcd equals alpha. Hence the first question has a negative answer for every alpha and no finite upper bound can depend only on the gcd and the divisor structure of alpha. The theorem applies also to K=0. Exact multiplicity and missing-value density in Question 9.2 remain open in this argument."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(ProblemSlugRef.Create("belbachir-ranjan-singh-question-91"), ResolutionKind.Proved))),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Arith/Density/DyadicPrimeAbundance")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Arith/Factorization/TotientSupportSumFibers"))
        ]));


    private static Formula SumFormula()
    {
        var n = X("n"); var p = X("p");
        return All("n", Nats(), EqF(Call("supportSumInt", n),
            SumOver(p, Call("primeFactors", n), Cast(Call("phi", p), Ints()))));
    }

    private static Formula MatchedFormula()
    {
        var a = X("alpha"); var c = X("c"); var m = X("m");
        var match = And(LeF(D(2), m), And(EqF(Cast(Call("phi", m), Ints()), a),
            EqF(c, Mul(Par(Sub(D(0), a)), Call("supportSumInt", m)))));
        return All("c", Ints(), All("alpha", Ints(), All("m", Nats(),
            Iff(Call("MatchedModulus", c, a, m), match))));
    }

    private static Formula SetFormula()
    {
        var a = X("alpha"); var c = X("c"); var m = X("m"); var p = X("p"); var n = X("n");
        var excluded = Some("m", Nats(), Some("p", Nats(), And(Call("MatchedModulus", c, a, m),
            And(Call("Prime", p), And(NotF(DividesF(p, m)), EqF(n, Mul(m, p)))))));
        var condition = And(LeF(D(4), n), And(NotF(Call("Prime", n)),
            And(EqF(Cast(Call("phi", n), Ints()), Add(c, Mul(a, Call("supportSumInt", n)))),
                NotF(excluded))));
        return All("c", Ints(), All("alpha", Ints(), All("n", Nats(),
            Iff(Member(n, Call("F", c, a)), condition))));
    }

    private static Formula ResultFormula()
    {
        var a = X("alpha"); var c = X("c"); var k = X("K"); var w = X("W"); var n = X("n");
        var witnesses = Some("W", Call("Finset", Nats()), And(LeF(k, Call("card", w)),
            ForMembers("n", w, Member(n, Call("F", c, a)))));
        var conclusion = Some("c", Ints(), And(LtF(D(0), c),
            And(DividesF(a, c), And(EqF(Cast(Call("gcd", c, a), Ints()), a), witnesses))));
        return All("alpha", Ints(), Imply(LtF(D(0), a), All("K", Nats(), conclusion)));
    }


    private static Formula Nats() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Ints() => Seq(Mathbb, Grp(F.Id("Z")));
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
    private static Formula Iff(Formula a, Formula b) => new Formula.Logic(Par(a), FormulaLogicOperator.Iff, Par(b));
    private static Formula NotF(Formula a) => Seq(Neg, Sp, Par(a));
    private static Formula Mul(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);
    private static Formula Sub(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula Add(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Cast(Formula a, Formula type) => Par(Seq(a, Colon, Sp, type));
    private static Formula DividesF(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Divides, b);
    private static Formula ForMembers(string name, Formula set, Formula body) =>
        All(name, Nats(), Imply(Member(X(name), set), body));
    private static Formula SumOver(Formula p, Formula set, Formula body) =>
        Seq(new Formula.Subscript(Sum, Seq(p, Sp, InMacro, Sp, set)), Sp, body);

}
