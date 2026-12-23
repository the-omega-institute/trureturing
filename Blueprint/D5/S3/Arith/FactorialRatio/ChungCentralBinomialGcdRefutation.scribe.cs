using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.FactorialRatio;

internal sealed class ChungCentralBinomialGcdRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/FactorialRatio/ChungCentralBinomialGcdRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Digit/chung2026centralbinomialgcd");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The odd central coprime binomial gcd conjecture fails at 10460353935.",
        H("Chung's odd central binomial gcd conjecture"), Blocks(
            Node("claim", "Conjecture 5.2", BiImp(Name("claim"), OddClaim()),
                "Chung's Conjecture 5.2 on page 10 asserts that for every odd integer n greater than two that is not a prime power, the gcd of B1 is np. The formal statement uses natural numbers and quantifies over every maximal prime power P = p^e at most n. The gcd of the empty set is zero.",
                AssessedProvenance.FromLiterature(Source),
                DescribeRole.Definition),
            Node("result", "Counterexample to Conjecture 5.2", Not(OddClaim()),
                "Put n = 10460353935. The Lucas primality certificate for Q = 10460353697 gives Q at most P by maximality. Both n and n-1 fail to be prime powers, so P is at most n-2. Since 3^21 < Q and n < 3^22, P cannot have base three. The ternary digits of n-1 restrict indices with a predecessor coefficient indivisible by three to twelve possibilities. Every such index violates the strict band or coprimality. Consequently nine divides every central coprime coefficient by the binomial multiplicative identity, whereas nine does not divide np.",
                AssessedProvenance.FromRepo(Source),
                resolution: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("chung-2026-central-binomial-gcd-conjecture-5-2"), ResolutionKind.Refuted)))));

    private static Formula OddClaim()
    {
        var n = V("n"); var P = V("P"); var p = V("p"); var e = V("e");
        return All("n", Imp(Lt(D(2), n), Imp(Call("Odd",n), Imp(Not(Call("IsPrimePow",n)),
            All("P", All("p", All("e", Imp(MaxPower(n,P,p,e), Eq(Gcd(n,P),Mul(n,p))))))))));
    }

    private static DocumentBlock Node(string name, string title, Formula formula, string prose,
        AssessedProvenance provenance, DescribeRole role = DescribeRole.Theorem,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create("chung-" + name.Replace("_", "-").ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.FromAuthor(Disp(formula)),
            provenance, Blocks(Paragraph(Text(prose))), role,
            openProblemResolutionClaim: resolution);

    private static Formula V(string name) => F.Id(name);
    private static Formula Name(string name)
    {
        var terms = new System.Collections.Generic.List<Formula>();
        foreach (var part in name.Split('.'))
        {
            if (terms.Count > 0) terms.Add(Dot);
            terms.Add(V(part));
        }
        return Seq(Operatorname, Grp(Seq([.. terms])));
    }
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Name(name), [.. args]);
    private static Formula Nat() => Seq(Mathbb, Grp(V("N")));
    private static Formula P(Formula x) => Seq(Open, x, Close);
    private static Formula All(string name, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), Nat(), body);
    private static Formula Eq(Formula x, Formula y) => new Formula.Relation(x, FormulaRelationOperator.Equal, y);
    private static Formula Lt(Formula x, Formula y) => new Formula.Relation(x, FormulaRelationOperator.LessThan, y);
    private static Formula Mul(Formula x, Formula y) => new Formula.Binary(x, FormulaBinaryOperator.Multiply, y);
    private static Formula Imp(Formula x, Formula y) => Seq(P(x), Sp, Implies, Sp, P(y));
    private static Formula BiImp(Formula x, Formula y) => Seq(P(x), Sp, F.Iff, Sp, P(y));
    private static Formula Not(Formula x) => Seq(Neg, P(x));
    private static Formula Band(Formula n, Formula p) => Call("B1", n, p);
    private static Formula MaxPower(Formula n, Formula P, Formula p, Formula e) =>
        Call("MaxPrimePower", n, P, p, e);
    private static Formula Gcd(Formula n, Formula p) => Call("Finset.gcd", Band(n,p), Name("id"));
}
