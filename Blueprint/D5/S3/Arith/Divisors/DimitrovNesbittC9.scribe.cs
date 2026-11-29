using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Divisors;

internal sealed class DimitrovNesbittC9Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/Divisors/DimitrovNesbittC9.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/ArithUnits/dimitrov2026c9");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The powered-sum Nesbitt lower bound holds for every n ≥ 2 and k ≥ 1.",
        H("Dimitrov's Conjecture 9"),
        Blocks(
            Node("claim", "Dimitrov Conjecture 9",
                "The source introduces the display on page 5 with “For every integers k ≥ 1 and n ≥ 2, we have”. "
                + "Nat.totient is Euler's totient. The prime-power product for psi is Dedekind's function, "
                + "and ArithmeticFunction.sigma 1 sums the positive divisors. The displayed powers are taken "
                + "after casting the function values and n to the reals.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("result", "The full Conjecture 9 inequality",
                "Write a, b and c for the powered totient, psi and divisor sum, and A=a(b+c), B=b(a+c), C=c(a+b). "
                + "Let u=(n−1)^k and v=(n+1)^k. The arithmetic bounds give 0 < a ≤ u ≤ v ≤ b ≤ c. "
                + "Applying mixed_bound with exponent one gives 0 < A ≤ B ≤ C and r ≤ B/A, with r=(u+v)/(2u) ≥ 1. "
                + "The normalized Nesbitt bound in DimitrovNesbittC8 at x=B/A and y=C/A gives "
                + "(4r²+r+1)/(2(r²+r)). Substitution gives the displayed lower bound, with (n²−1)^k=uv.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Source),
                new OpenProblemResolutionClaim(ProblemSlugRef.Create("dimitrov-2606-12484-conjecture-9"), ResolutionKind.Proved))
        )));

    private static DocumentBlock Node(string name, string title, string prose,
        DescribeRole role, AssessedProvenance provenance, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create("dimitrov-c9-" + name), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(Disp(ClaimBody())), provenance, Blocks(Paragraph(Text(prose))), role, resolution);

    private static Formula ClaimBody()
    {
        Formula n = F.Id("n");
        Formula k = F.Id("k");
        Formula p = Pow(Phi(n), k);
        Formula q = Pow(Psi(n), k);
        Formula s = Pow(Sigma(n), k);
        Formula a = Mul(p, Parenthesized(Add(q, s)));
        Formula b = Mul(q, Parenthesized(Add(p, s)));
        Formula c = Mul(s, Parenthesized(Add(p, q)));
        Formula lhs = Add(Add(Div(a, Add(b, c)), Div(b, Add(a, c))), Div(c, Add(a, b)));
        Formula nm1 = Sub(Cast(n), D(1));
        Formula np1 = Add(Cast(n), D(1));
        Formula nsqSubOne = Sub(Pow(Cast(n), D(2)), D(1));
        Formula twiceK = Mul(D(2), k);
        Formula numerator = Add(Add(Mul(D(5), Pow(nm1, twiceK)), Mul(D(5), Pow(nsqSubOne, k))),
            Mul(D(2), Pow(np1, twiceK)));
        Formula u = Pow(nm1, k);
        Formula v = Pow(np1, k);
        Formula denominator = Mul(Parenthesized(Add(Mul(D(3), u), v)), Parenthesized(Add(u, v)));
        return All("n", Naturals(), Imp(Le(D(2), n),
            All("k", Naturals(), Imp(Le(D(1), k), Ge(lhs, Div(numerator, denominator))))));
    }

    private static Formula Phi(Formula n) => Cast(Call(Q("Nat", "totient"), n));
    private static Formula Psi(Formula n) => Cast(Call(Named("psi"), n));
    private static Formula Sigma(Formula n) => Cast(Call(Q("ArithmeticFunction", "sigma"), D(1), n));
    private static Formula Cast(Formula value) => Parenthesized(Seq(value, Colon, Sp, Reals()));
    private static Formula Pow(Formula value, Formula exponent) => new Formula.Power(Parenthesized(value), exponent);
    private static Formula Div(Formula numerator, Formula denominator) => new Formula.Fraction(numerator, denominator);
    private static Formula Add(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Sub(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Mul(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Le(Formula left, Formula right) => new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Ge(Formula left, Formula right) => new Formula.Relation(left, FormulaRelationOperator.GreaterThanOrEqual, right);
    private static Formula Imp(Formula left, Formula right) => new Formula.Logic(Parenthesized(left), FormulaLogicOperator.Implies, Parenthesized(right));
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Named(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Q(string owner, string name) => Seq(Named(owner), Dot, Named(name));
    private static Formula Call(Formula function, params Formula[] args) => new Formula.Apply(function, [.. args]);
    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula Naturals() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Reals() => Seq(Mathbb, Grp(F.Id("R")));
}
