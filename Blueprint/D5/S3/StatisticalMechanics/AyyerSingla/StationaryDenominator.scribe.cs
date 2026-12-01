using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.StatisticalMechanics.AyyerSingla;

internal sealed class StationaryDenominatorDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/StatisticalMechanics/AyyerSingla/StationaryDenominator.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/StatisticalMechanics/ayyersingla2019randommotion");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Stationarity and rational linear factorization for the finite-ring addition and multiplication chain.",
        H("The finite-ring stationary denominator"),
        Blocks(
            Node("transition", "Transition probabilities", Transition(),
                "The chain adds a uniform ring element with probability a and multiplies by a uniform ring element with probability one minus a. The two counts enumerate the respective choices reaching x from y.",
                DescribeRole.Definition, true),
            Node("Stationary", "Stationary probability vector", Stationarity(),
                "The vector is nonnegative, has total mass one, and satisfies the one-step balance equation in each state.",
                DescribeRole.Definition, true),
            Node("result", "The reduced common denominator splits over the rationals", Result(),
                "Multiplication from y gives a uniform sample from yR because all nonempty additive fibers have the same size. Stationarity is constant on the generators of a principal ideal I. Grouping the balance equation by ideals gives the diagonal factor card(I) minus the number of generators plus that number times a. Strictly larger ideals supply the remaining terms. Descending induction clears them with one common product, whose factors are positive for a greater than zero. The same recursion gives a nonnegative vector, and summing the balance equations yields total mass one. Every reduced denominator divides the common product, as does their least common multiple.",
                DescribeRole.Theorem, false),
            Node("product_support_moment", "Support moments of prime-field products", ProductMoment(),
                "The moment is the mass of states nonzero at every coordinate in S. After multiplication the event is the intersection of the corresponding events for the initial state and the uniform multiplier. Its uniform probability is the product of the nonzero fractions on the selected coordinates.",
                DescribeRole.Theorem, false))));

    private static DocumentBlock Node(string name, string title, Formula formula, string text,
        DescribeRole role, bool literature, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create("ayyer-" + name.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.FromAuthor(formula),
            literature ? AssessedProvenance.FromLiterature(Source) : AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(text))), role, resolution);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
    private static Formula Reg(string name) => Seq(Mathbb, Grp(F.Id(name)));
    private static Formula All(string x, Formula t, Formula b) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(x), t, b);
    private static Formula Ex(string x, Formula t, Formula b) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(x), t, b);
    private static Formula Rel(Formula a, FormulaRelationOperator op, Formula b) => new Formula.Relation(a, op, b);
    private static Formula Eq(Formula a, Formula b) => Rel(a, FormulaRelationOperator.Equal, b);
    private static Formula Lt(Formula a, Formula b) => Rel(a, FormulaRelationOperator.LessThan, b);
    private static Formula Le(Formula a, Formula b) => Rel(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula Add(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Sub(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula Mul(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);
    private static Formula Div(Formula a, Formula b) => new Formula.Fraction(a, b);
    private static Formula Arr(Formula a, Formula b) => new Formula.TypeArrow(a, b);
    private static Formula Ring(Formula body)
    {
        var r = F.Id("R");
        return All("R", F.Id("Type"), Seq(
            OpenBracket, Call("CommRing", r), CloseBracket, Sp,
            OpenBracket, Call("Fintype", r), CloseBracket, Sp,
            OpenBracket, Call("DecidableEq", r), CloseBracket, Sp, body));
    }

    private static Formula Transition()
    {
        Formula r = F.Id("R"), a = F.Id("a"), y = F.Id("y"), x = F.Id("x");
        var addCount = Call("count", Call("addFiber", r, y, x));
        var mulCount = Call("count", Call("mulFiber", r, y, x));
        return Disp(Ring(All("a", Reg("R"), All("y", r, All("x", r,
            Eq(Call("transition", a, y, x),
                Div(Add(Mul(a, addCount), Mul(Sub(D(1), a), mulCount)), Call("card", r))))))));
    }

    private static Formula Stationarity()
    {
        Formula r = F.Id("R"), a = F.Id("a"), p = F.Id("pi"), x = F.Id("x"), y = F.Id("y");
        var px = new Formula.Apply(p, [x]);
        var py = new Formula.Apply(p, [y]);
        var total = Seq(Sum, Underscore, Grp(Seq(x, InMacro, Sp, r)), Sp, px);
        var arrives = Seq(Sum, Underscore, Grp(Seq(y, InMacro, Sp, r)), Sp,
            Mul(py, Call("transition", a, y, x)));
        return Disp(Ring(All("a", Reg("R"), All("pi", Arr(r, Reg("R")),
            new Formula.Logic(Call("Stationary", a, p), FormulaLogicOperator.Iff,
                And(All("x", r, Le(D(0), px)),
                    And(Eq(total, D(1)), All("x", r, Eq(px, arrives)))))))));
    }

    private static Formula Result()
    {
        Formula r = F.Id("R"), a = F.Id("a"), p = F.Id("pi"), x = F.Id("x");
        Formula d = F.Id("D"), n = F.Id("N");
        var qx = Seq(Reg("Q"), OpenBracket, F.Id("X"), CloseBracket);
        var pos = Lt(D(0), a);
        var range = And(pos, Le(a, D(1)));
        var stat = Call("Stationary", a, p);
        var dEval = Call("eval", a, d);
        var nx = new Formula.Apply(n, [x]);
        var ratio = Div(Call("eval", a, nx), dEval);
        var existsUnique = Seq(Exists, Sp, Bang, Sp, p, Colon, Sp, Arr(r, Reg("R")), Comma, Sp, stat);
        var lcm = Seq(Operatorname, Grp(F.Id("lcm")), Underscore, Grp(Seq(x, InMacro, Sp, r)),
            Sp, Call("denom", Div(Call("embed", nx), Call("embed", d))));
        return Disp(Ring(Ex("D", qx, Ex("N", Arr(r, qx),
            And(All("a", Reg("R"), Imp(pos, Lt(D(0), dEval))),
                And(All("a", Reg("R"), Imp(range, existsUnique)),
                    And(All("a", Reg("R"), All("pi", Arr(r, Reg("R")),
                        Imp(And(range, stat), All("x", r, Eq(new Formula.Apply(p, [x]), ratio))))),
                        Call("Splits", lcm))))))));
    }

    private static Formula ProductMoment()
    {
        Formula k = F.Id("K"), p = F.Id("p"), s = F.Id("S"), a = F.Id("a"), pi = F.Id("pi");
        var r = Call("productRing", p);
        var c = Call("uniformMoment", p, s);
        var mu = Call("supportMoment", p, s, pi);
        var equation = Eq(Mul(Sub(D(1), Mul(Sub(D(1), a), c)), mu), Mul(a, c));
        return Disp(All("K", F.Id("Type"), Seq(OpenBracket, Call("Fintype", k), CloseBracket, Sp,
            OpenBracket, Call("DecidableEq", k), CloseBracket, Sp,
            All("p", Arr(k, Reg("N")), Imp(Call("primeCoordinates", p),
                All("a", Reg("R"), All("pi", Arr(r, Reg("R")), All("S", Call("Finset", k),
                    Imp(Call("Stationary", a, pi), equation)))))))));
    }
}
