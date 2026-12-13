using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Separator.NativePrimeRows;

internal sealed class MangoldtCancellationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The deleted center charge controls the complete opposite-arm Mangoldt row.",
        H("Arithmetic cancellation after deleting the center"),
        Blocks(
            Paragraph(Text("Let Lambda be the von Mangoldt function. For natural n and N put "
                + "C(n,N)=sum over integers m with 2<=m<=N of Lambda(nm)/m. "
                + "The endpoints are inclusive; the sum is empty when N<2. "
                + "There is no relation required between n and N.")),
            Describe.Lean(
                DescribeId.Create("opposite-arm-mangoldt-charge"),
                DeclarationHandle.Create(
                    "D5/S3/Weil/Separator/NativePrimeRows/MangoldtCancellation.opposite_arm_charge"),
                H("The omitted root charge pays the opposite arm"),
                StatementSource.FromAuthor(Statement()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If a summand is nonzero, nm is a power of a prime p. "
                    + "Since n,m>=2, both are positive powers of p. Thus p is the least prime "
                    + "factor of n, and Lambda(nm)=Lambda(n). The supported integers m embed "
                    + "injectively in p,p^2,...,p^N: the exponent is at most m and hence at most N. "
                    + "Their reciprocal sum is bounded by the geometric sum, which is at most "
                    + "1/(p-1)<=1. If n is not a prime power, every summand vanishes. "
                    + "The divisor identity sum over d dividing n of Lambda(d)=log n then "
                    + "cancels the missing term d=n against the entire opposite-arm row."))),
                DescribeRole.Theorem),
            Paragraph(Text("For the native integer and reciprocal grid with positive weight "
                + "w(n)=n^(-1/2), the downward same-arm weighted row after deleting the shared "
                + "center is the sum of Lambda(d) over proper divisors d of n. "
                + "The opposite arm contributes C(n,N), including m=n whenever it is in range. "
                + "Their sum is therefore at most log n. The upward row, its harmonic "
                + "Mangoldt estimate, the matrix norm deduction and the original test-function "
                + "localization are separate steps. This arithmetic inequality uses neither "
                + "the Riemann hypothesis nor a prime number asymptotic."))),
        []));

    private static Formula Statement()
    {
        Formula n = F.Id("n"), cap = F.Id("N"), m = F.Id("m"), d = F.Id("d");
        Formula row = SumOver("m", Call("Icc", D(2), cap),
            new Formula.Fraction(Call("Lambda", Multiply(n, m)), m));
        Formula down = SumOver("d", Call("erase", Call("divisors", n), n), Call("Lambda", d));
        Formula bound = All(Le(D(0), row), Le(row, Call("Lambda", n)),
            Le(Add(down, row), Call("log", n)));
        return Disp(new Formula.BindMany(FormulaQuantifier.ForAll,
            [Bound("n", F.Id("Nat")), Bound("N", F.Id("Nat"))],
            new Formula.Logic(Le(D(2), n), FormulaLogicOperator.Implies, bound)));
    }

    private static Formula.BoundVariable Bound(string name, Formula domain) =>
        new(FormulaIdentifier.Create(name), domain);
    private static Formula SumOver(string name, Formula set, Formula body) =>
        Seq(Sum, Underscore, Grp(new Formula.Relation(F.Id(name),
            FormulaRelationOperator.MemberOf, set)), Sp, Grp(body));
    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Le(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula All(params Formula[] clauses)
    {
        Formula result = clauses[^1];
        for (int i = clauses.Length - 2; i >= 0; --i)
            result = new Formula.Logic(clauses[i], FormulaLogicOperator.And, result);
        return result;
    }
}
