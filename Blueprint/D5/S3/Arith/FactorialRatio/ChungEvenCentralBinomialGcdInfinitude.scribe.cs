using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.FactorialRatio;

internal sealed class ChungEvenCentralBinomialGcdInfinitudeDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/FactorialRatio/ChungEvenCentralBinomialGcdInfinitude.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Digit/chung2026centralbinomialgcd");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Infinitely many even central coprime binomial gcd exceptions lie outside the family 2^s+2.",
        H("Infinitely many even central binomial gcd exceptions"), Blocks(
            Node("MaxPrimePower", "Largest prime power", MaxDefinition(),
                "On page 2, Chung writes P = p^e for the largest prime power at most n, with p prime and e positive. The formal predicate uses natural numbers. Since P is at most n, natural subtraction n-P gives Chung's lower endpoint b(n).",
                AssessedProvenance.FromLiterature(Source),
                DescribeRole.Definition),
            Node("B1", "Central coprime binomial coefficients", BandDefinition(),
                "On pages 2–3, Chung defines B1 using the strict band n-P < k < P and gcd(n,k) = 1. For P at most n, the formal set uses natural subtraction and takes the image under Nat.choose n of the indices from zero through n satisfying the strict band and Nat.Coprime n k. The gcd of the empty set is zero, as in the paper.",
                AssessedProvenance.FromLiterature(Source),
                DescribeRole.Definition),
            Node("mem_B1_iff", "Membership in the central band", BandMembership(),
                "When P is at most n, a member of the finite image has exactly the indicated index description. The inequalities already imply the index lies in the natural range.",
                AssessedProvenance.FromRepo(Source)),
            Node("max_exists", "Existence of a maximal prime power",
                All("n", Imp(Le(D(2), V("n")), Ex("P", Ex("p", Ex("e", MaxPower(V("n"), V("P"), V("p"), V("e"))))))),
                "The finite set of prime powers at most n contains two. Its maximum supplies P and a prime base with positive exponent.",
                AssessedProvenance.FromRepo(Source)),
            Node("result", "Infinitude of the other even exceptions", Infinitude(),
                "For every cutoff, take an odd t at least five and the first positive j for which three to the power 9j exceeds two to the power t+14j. The ratio at this crossing is less than five quarters. For r=t+14j and a=r-2, the even row n=5*2^a+2 admits a power of three strictly between 2^r and n. Every maximal prime power lies above 2^r and below the next power of two, so its prime base is odd. Binary Lucas congruences force every admissible predecessor coefficient to be even. The binomial multiplicative identity yields divisibility by four throughout the band, while the product np has only one factor of two. Arbitrarily large cutoffs give the asserted infinite set.",
                AssessedProvenance.FromRepo(Source),
                resolution: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("chung-2026-central-binomial-gcd-even-infinitude"), ResolutionKind.Proved)))));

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

    private static Formula Infinitude()
    {
        var n=V("n"); var P=V("P"); var p=V("p"); var e=V("e");
        var condition = And(Le(D(2),n), Call("Even",n), Not(Call("IsPrimePow",n)),
            All("s", Not(Eq(n,Add(Pow(D(2), V("s")), D(2))))),
            All("P", All("p", All("e", Imp(MaxPower(n,P,p,e),Not(Eq(Gcd(n,P),Mul(n,p))))))));
        return Call("Set.Infinite", Seq(OpenBrace,n,Sp,Colon,Sp,Nat(),Sp,Mid,Sp,condition,CloseBrace));
    }

    private static DocumentBlock Node(string name, string title, Formula formula, string prose,
        AssessedProvenance provenance, DescribeRole role = DescribeRole.Theorem,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create((name == "result" ? "chung-even-" : "chung-") + name.Replace("_", "-").ToLowerInvariant()),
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
    private static Formula Le(Formula x, Formula y) => new Formula.Relation(x, FormulaRelationOperator.LessThanOrEqual, y);
    private static Formula Mul(Formula x, Formula y) => new Formula.Binary(x, FormulaBinaryOperator.Multiply, y);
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
    private static Formula Not(Formula x) => Seq(Neg, P(x));
    private static Formula Ex(string name, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), Nat(), body);
    private static Formula Sub(Formula x, Formula y) => new Formula.Binary(x, FormulaBinaryOperator.Subtract, y);
    private static Formula BiImp(Formula x, Formula y) => Seq(P(x), Sp, F.Iff, Sp, P(y));
    private static Formula Mem(Formula x, Formula y) => Seq(x, Sp, InMacro, Sp, y);
    private static Formula Band(Formula n, Formula p) => Call("B1", n, p);
    private static Formula MaxPower(Formula n, Formula P, Formula p, Formula e) =>
        Call("MaxPrimePower", n, P, p, e);
    private static Formula Gcd(Formula n, Formula p) => Call("Finset.gcd", Band(n,p), Name("id"));
}
