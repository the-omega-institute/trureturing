using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.FactorialRatio;

internal sealed class ChungEvenCentralBinomialGcdInfinitudeDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/FactorialRatio/ChungEvenCentralBinomialGcdInfinitude.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Factorization/chung2026centralbinomialgcd");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Infinitely many even central coprime binomial gcd exceptions lie outside the family 2^s+2.",
        H("Infinitely many even central binomial gcd exceptions"), Blocks(
            Node("result", "Infinitude of the other even exceptions", Infinitude(),
                "For every cutoff, take an odd t at least five and the first positive j for which three to the power 9j exceeds two to the power t+14j. The ratio at this crossing is less than five quarters. For r=t+14j and a=r-2, the even row n=5*2^a+2 admits a power of three strictly between 2^r and n. Every maximal prime power lies above 2^r and below the next power of two, so its prime base is odd. Binary Lucas congruences force every admissible predecessor coefficient to be even. The binomial multiplicative identity yields divisibility by four throughout the band, while the product np has only one factor of two. Arbitrarily large cutoffs give the asserted infinite set.",
                resolution: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("chung-2026-central-binomial-gcd-even-infinitude"), ResolutionKind.Proved)))));

    private static Formula Infinitude()
    {
        var n=V("n"); var P=V("P"); var p=V("p"); var e=V("e");
        var condition = And(Le(D(2),n), Call("Even",n), Not(Call("IsPrimePow",n)),
            All("s", Not(Eq(n,Add(Pow(D(2), V("s")), D(2))))),
            All("P", All("p", All("e", Imp(MaxPower(n,P,p,e),Not(Eq(Gcd(n,P),Mul(n,p))))))));
        return Call("Set.Infinite", Seq(OpenBrace,n,Sp,Colon,Sp,Nat(),Sp,Mid,Sp,condition,CloseBrace));
    }

    private static DocumentBlock Node(string name, string title, Formula formula, string prose,
        DescribeRole role = DescribeRole.Theorem, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create("chung-even-" + name.Replace("_", "-").ToLowerInvariant()),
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
    private static Formula Eq(Formula x, Formula y) => new Formula.Relation(x, FormulaRelationOperator.Equal, y);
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
    private static Formula Band(Formula n, Formula p) => Call("B1", n, p);
    private static Formula MaxPower(Formula n, Formula P, Formula p, Formula e) =>
        Call("MaxPrimePower", n, P, p, e);
    private static Formula Gcd(Formula n, Formula p) => Call("Finset.gcd", Band(n,p), Name("id"));
}
