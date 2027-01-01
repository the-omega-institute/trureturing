using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Additive;

internal sealed class GoldbachIntervalsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Arith/Additive/GoldbachIntervals.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two successive prime windows give even sums of odd primes "
        + "near any real target at least six.",
        H("Goldbach intervals with a common summand"),
        Blocks(
            Describe.Lean(DescribeId.Create("goldbach-radius"),
                DeclarationHandle.Create(Module + "radius"),
                H("A one-sided prime window"),
                StatementSource.FromAuthor(RadiusFormula()), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Write E for the radius. At an upper endpoint t at least 5000, "
                    + "the total error from the two psi estimates, when both apply, is at most "
                    + "twice seven eighths of the square root times the squared logarithm. "
                    + "Removing higher powers at the upper endpoint costs at most "
                    + "twice the square root times the logarithm."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("goldbach-intervals"),
                DeclarationHandle.Create(Module + "goldbach_intervals"),
                H("A fixed first prime and a weighted supply of second primes"),
                StatementSource.FromAuthor(IntervalsFormula()), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Alpöge's theorem on the zeros of the Riemann zeta function gives the "
                        + "Riemann hypothesis used in the Schoenfeld-type estimate for psi. "
                        + "For a lower endpoint below 5000, the elementary upper bound for theta "
                        + "by the endpoint times log 4 suffices. Between 3 and 5000 the radius "
                        + "exceeds the endpoint itself.")),
                    Paragraph(Text(
                        "Choose an odd prime in the window ending at x minus y. "
                        + "The remainder r equals x minus p. Count the primes above "
                        + "the larger of 2 and r minus h, up to and including r. "
                        + "Their logarithmic mass exceeds the truncated width minus E(r). "
                        + "When h reaches E(r), this gives a prime unless the truncation "
                        + "intervenes, in which case 3 is available. "
                        + "Distinct second primes give distinct even sums.")),
                    Paragraph(Text(
                        "For y equal to 3 this places an even sum in the interval ending at x "
                        + "of length E(3 + E(x − 3)), open on the left. As x grows, this length "
                        + "has order x to the one-quarter power times the cube of log x. "
                        + "The result allows equal primes and does not require "
                        + "the sum to equal x."))),
                DescribeRole.Theorem))));

    private static readonly Formula R = Seq(Mathbb, Grp(F.Id("R")));
    private static readonly Formula N = Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Fn(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
    private static Formula E(Formula t) => new Formula.Apply(F.Id("E"), [t]);
    private static Formula All(string v, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(v), type, body);
    private static Formula Some(string v, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(v), type, body);
    private static Formula Below(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula AtMost(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Par(Formula a) => Seq(Open, a, Close);
    private static Formula And(params Formula[] clauses) =>
        clauses.Select(Par).Aggregate((a, b) => Seq(a, Sp, Land, Sp, b));
    private static Formula Imp(Formula a, Formula b) =>
        new Formula.Logic(Par(a), FormulaLogicOperator.Implies, Par(b));
    private static Formula Add(Formula a, Formula b) =>
        new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Sub(Formula a, Formula b) =>
        new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);

    private static Formula RadiusFormula()
    {
        var t = F.Id("t");
        var log = Fn("log", t);
        var factor = Add(Seq(Frac, Grp(D(7)), Grp(D(4)), Sp, new Formula.Power(Par(log), D(2))),
            Seq(D(2), Sp, log));
        return Disp(All("t", R, new Formula.Relation(E(t), FormulaRelationOperator.Equal,
            Seq(Sqrt, Grp(t), Sp, Par(factor)))));
    }

    private static Formula IntervalsFormula()
    {
        var x = F.Id("x");
        var y = F.Id("y");
        var p = F.Id("p");
        var h = F.Id("h");
        var q = F.Id("q");
        var set = F.Id("Q");
        var a = Sub(x, y);
        var r = Sub(x, p);
        var sum = Add(p, q);
        var member = new Formula.Relation(q, FormulaRelationOperator.MemberOf, set);
        var terms = All("q", N, Imp(member, And(Fn("Prime", q), Fn("Odd", q), Fn("Even", sum),
            Below(Sub(x, h), sum), AtMost(sum, x))));
        var mass = Seq(new Formula.Subscript(Sum, member), Sp, Fn("log", q));
        var supply = All("h", R, Some("Q", Fn("Finset", N), And(terms,
            Below(Fn("min", h, Sub(r, D(2))), Add(E(r), mass)),
            Imp(AtMost(E(r), h), Fn("Nonempty", set)))));
        var conclusion = Some("p", N, And(Fn("Prime", p), Fn("Odd", p),
            Below(Sub(a, E(a)), p), AtMost(p, a), Below(E(r), E(Add(y, E(a)))), supply));
        return Disp(All("x", R, All("y", R,
            Imp(And(AtMost(D(3), y), AtMost(D(3), a)), conclusion))));
    }
}
