using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.FactorialRatio;

internal sealed class ChungCentralBinomialGcdRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/FactorialRatio/ChungCentralBinomialGcdRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Factorization/chung2026centralbinomialgcd");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The odd central coprime binomial gcd conjecture fails at 10460353935.",
        H("Chung's odd central binomial gcd conjecture"), Blocks(
            Node("MaxPrimePower", "Largest prime power", MaxDefinition(),
                "The paper writes P = p^e for the largest prime power at most n, with p prime and e positive. The lower edge of the central band is n-P.",
                DescribeRole.Definition),
            Node("B1", "Central coprime binomial coefficients", BandDefinition(),
                "The finite set is the image of the admissible lower indices under the binomial coefficient. Both band inequalities are strict, and coprimality is with the row index.",
                DescribeRole.Definition),
            Node("mem_B1_iff", "Membership in the central band", BandMembership(),
                "When P is at most n, a member of the finite image has exactly the indicated index description. The inequalities already imply the index lies in the natural range."),
            Node("claim", "Conjecture 5.2", BiImp(Name("claim"), OddClaim()),
                "Chung's Conjecture 5.2 on page 10 asserts that for every odd integer n greater than two that is not a prime power, the gcd of B1 is np.",
                DescribeRole.Definition),
            Node("max_exists", "Existence of a maximal prime power",
                All("n", Imp(Le(D(2), V("n")), Ex("P", Ex("p", Ex("e", MaxPower(V("n"), V("P"), V("p"), V("e"))))))),
                "The finite set of prime powers at most n contains two. Its maximum supplies P and a prime base with positive exponent."),
            Node("result", "Counterexample to Conjecture 5.2", Not(OddClaim()),
                "Put n = 10460353935. A Lucas primality certificate for 10460353697 bounds every maximal prime power below n-1 and forces its base away from three. The ternary digits of n-1 restrict indices with a predecessor coefficient indivisible by three to twelve possibilities. Every such index violates the strict band or coprimality. Consequently nine divides every central coprime coefficient by the binomial multiplicative identity, whereas nine does not divide np.",
                resolution: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("chung-2026-central-binomial-gcd-conjecture-5-2"), ResolutionKind.Refuted)))));

    private static Formula MaxDefinition()
    {
        var n = V("n"); var P = V("P"); var p = V("p"); var e = V("e");
        var q = V("q"); var f = V("f");
        return All("n", All("P", All("p", All("e", BiImp(MaxPower(n,P,p,e),
            And(Call("Nat.Prime", p), Lt(D(0),e), Eq(P,Pow(p,e)), Le(P,n),
                All("q", All("f", Imp(Call("Nat.Prime",q), Imp(Lt(D(0),f),
                    Imp(Le(Pow(q,f),n), Le(Pow(q,f),P))))))))))));
    }

    private static Formula BandDefinition()
    {
        var n = V("n"); var p = V("P"); var k = V("k");
        return All("n", All("P", Eq(Band(n,p),
            Seq(OpenBrace, Call("Nat.choose",n,k), Sp, Mid, Sp,
                k, Sp, InMacro, Sp, Call("Finset.range",Add(n,D(1))), Comma, Sp,
                And(Lt(Sub(n,p),k), Lt(k,p), Call("Nat.Coprime",n,k)), CloseBrace))));
    }

    private static Formula BandMembership()
    {
        var n = V("n"); var p = V("P"); var a = V("a"); var k = V("k");
        return All("n", All("P", All("a", Imp(Le(p,n), BiImp(Mem(a,Band(n,p)),
            Ex("k", And(Lt(Sub(n,p),k), Lt(k,p), Call("Nat.Coprime",n,k),
                Eq(Call("Nat.choose",n,k),a))))))));
    }

    private static Formula OddClaim()
    {
        var n = V("n"); var P = V("P"); var p = V("p"); var e = V("e");
        return All("n", Imp(Lt(D(2), n), Imp(Call("Odd",n), Imp(Not(Call("IsPrimePow",n)),
            All("P", All("p", All("e", Imp(MaxPower(n,P,p,e), Eq(Gcd(n,P),Mul(n,p))))))))));
    }

    private static DocumentBlock Node(string name, string title, Formula formula, string prose,
        DescribeRole role = DescribeRole.Theorem, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create("chung-" + name.Replace("_", "-").ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.FromAuthor(Disp(formula)),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), role,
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
    private static Formula Ex(string name, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), Nat(), body);
    private static Formula Eq(Formula x, Formula y) => new Formula.Relation(x, FormulaRelationOperator.Equal, y);
    private static Formula Lt(Formula x, Formula y) => new Formula.Relation(x, FormulaRelationOperator.LessThan, y);
    private static Formula Le(Formula x, Formula y) => new Formula.Relation(x, FormulaRelationOperator.LessThanOrEqual, y);
    private static Formula Mul(Formula x, Formula y) => new Formula.Binary(x, FormulaBinaryOperator.Multiply, y);
    private static Formula Sub(Formula x, Formula y) => new Formula.Binary(x, FormulaBinaryOperator.Subtract, y);
    private static Formula Add(Formula x, Formula y) => new Formula.Binary(x, FormulaBinaryOperator.Add, y);
    private static Formula Pow(Formula x, Formula y) => new Formula.Power(x, y);
    private static Formula And(params Formula[] clauses)
    {
        var terms = new System.Collections.Generic.List<Formula>();
        foreach (var clause in clauses)
        {
            if (terms.Count > 0) terms.AddRange([Sp, Land, Sp]);
            terms.Add(P(clause));
        }
        return Seq([.. terms]);
    }
    private static Formula Imp(Formula x, Formula y) => Seq(P(x), Sp, Implies, Sp, P(y));
    private static Formula BiImp(Formula x, Formula y) => Seq(P(x), Sp, F.Iff, Sp, P(y));
    private static Formula Not(Formula x) => Seq(Neg, P(x));
    private static Formula Mem(Formula x, Formula y) => Seq(x, Sp, InMacro, Sp, y);
    private static Formula Band(Formula n, Formula p) => Call("B1", n, p);
    private static Formula MaxPower(Formula n, Formula P, Formula p, Formula e) =>
        Call("MaxPrimePower", n, P, p, e);
    private static Formula Gcd(Formula n, Formula p) => Call("Finset.gcd", Band(n,p), Name("id"));
}
