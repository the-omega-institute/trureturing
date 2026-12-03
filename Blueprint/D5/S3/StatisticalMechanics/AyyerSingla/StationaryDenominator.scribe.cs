using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.StatisticalMechanics.AyyerSingla;

internal sealed class StationaryDenominatorDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/StatisticalMechanics/AyyerSingla/StationaryDenominator.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/ayyersingla2019randommotion");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Stationarity and rational linear factorization for the finite-ring addition and multiplication chain.",
        H("The finite-ring stationary denominator"),
        Blocks(
            Node("transition", "Transition probabilities", Transition(),
                "The chain adds a uniform ring element with probability a and multiplies by a uniform ring element with probability one minus a. Each filtered finset contains the choices reaching x from y. Both fiber cardinalities and the ring cardinality are cast to the reals before division.",
                DescribeRole.Definition, true),
            Node("Stationary", "Stationary probability vector", Stationarity(),
                "The vector is nonnegative, has total mass one, and satisfies the one-step balance equation in each state.",
                DescribeRole.Definition, true),
            Node("result", "The reduced common denominator splits over the rationals", Result(),
                "Multiplication from y gives a uniform sample from yR because all nonempty additive fibers have the same size. Stationarity is constant on the generators of a principal ideal I. Grouping the balance equation by ideals gives the diagonal factor card(I) minus the number of generators plus that number times a. Strictly larger ideals supply the remaining terms. Descending induction clears them with one common product, whose factors are positive for a greater than zero. The same recursion gives a nonnegative vector, and summing the balance equations yields total mass one. Every reduced denominator divides the common product, as does their least common multiple. This proves the qualitative factorization asked for in Section 7 over the rationals. Polynomial.eval₂ uses the rational-to-real coefficient map for evaluation, and RatFunc.denom takes the reduced denominator in the rational function field.",
                DescribeRole.Theorem, false),
            Node("product_support_moment", "Support moments of prime-field products", ProductMoment(),
                "The state space is the dependent product of residue fields, with a prime fact and a nonzero-modulus instance for each coordinate. The moment is the mass of states nonzero at every coordinate in S. After multiplication the event is the intersection of the corresponding events for the initial state and the uniform multiplier. Its uniform probability is the product of the nonzero fractions on the selected coordinates.",
                DescribeRole.Theorem, false))));

    private static DocumentBlock Node(string name, string title, Formula formula, string text,
        DescribeRole role, bool literature) =>
        Describe.Lean(DescribeId.Create("ayyer-" + name.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.FromAuthor(formula),
            literature ? AssessedProvenance.FromLiterature(Source) : AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(text))), role,
            openProblemResolutionClaim: name == "result"
                ? new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("ayyer-singla-2019-stationary-denominator-factorization"),
                    ResolutionKind.Proved)
                : null);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(Qualified(name))), [.. args]);
    private static Formula Qualified(string name) =>
        Seq([.. name.Split('.').SelectMany((part, i) => i == 0
            ? new[] { F.Id(part) }
            : new[] { Dot, F.Id(part) })]);
    private static Formula EvalReal(Formula a, Formula polynomial) => new Formula.Apply(
        Seq(Operatorname, Grp(Qualified("Polynomial.eval")), Underscore, Grp(D(2))),
        [Call("Rat.castHom", Reg("R")), a, polynomial]);
    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula Cast(Formula value, Formula type) => Parenthesized(Seq(value, Sp, Colon, Sp, type));
    private static Formula Instance(Formula type) => Seq(OpenBracket, type, CloseBracket);
    private static Formula LambdaOf(Formula x, Formula type, Formula body) =>
        Parenthesized(Seq(LambdaLower, Sp, x, Sp, Colon, Sp, type, Comma, Sp, body));
    private static Formula SumOver(Formula x, Formula type, Formula summand) =>
        Seq(Sum, Underscore, Grp(Seq(x, InMacro, Sp, type)), Sp, summand);
    private static Formula ProductOver(Formula i, Formula domain, Formula factor) =>
        Seq(Prod, Underscore, Grp(Seq(i, InMacro, Sp, domain)), Sp, factor);
    private static Formula Let(Formula name, Formula type, Formula value, Formula body) =>
        Seq(TextWord("let"), Sp, name, Sp, Colon, Sp, type, Sp, Colon, F.Eq, Sp, value, Quad, TextWord("in"), Sp, body);
    private static Formula TextWord(string word) => Seq(F.Text, Grp(F.Id(word)));
    private static Formula Indicator(Formula condition) =>
        Parenthesized(Seq(TextWord("if"), Sp, condition, Sp, TextWord("then"), Sp, D(1),
            Sp, TextWord("else"), Sp, D(0)));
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
        return All("R", Seq(F.Id("Type"), Star), Seq(
            OpenBracket, Call("CommRing", r), CloseBracket, Sp,
            OpenBracket, Call("Fintype", r), CloseBracket, Sp,
            OpenBracket, Call("DecidableEq", r), CloseBracket, Sp, body));
    }

    private static Formula Transition()
    {
        Formula r = F.Id("R"), a = F.Id("a"), y = F.Id("y"), x = F.Id("x");
        Formula t = F.Id("t");
        Formula Count(Formula operation) => Cast(Call("Finset.card",
            Call("Finset.filter", LambdaOf(t, r, Eq(operation, x)), Qualified("Finset.univ"))), Reg("R"));
        var card = Cast(Call("Fintype.card", r), Reg("R"));
        var addition = Div(Mul(a, Count(Add(y, t))), card);
        var multiplication = Div(Mul(Sub(D(1), a), Count(Mul(y, t))), card);
        return Disp(Ring(All("a", Reg("R"), All("y", r, All("x", r,
            Eq(Call("transition", a, y, x), Add(addition, multiplication)))))));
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
        var dEval = EvalReal(a, d);
        var nx = new Formula.Apply(n, [x]);
        var ratio = Div(EvalReal(a, nx), dEval);
        var existsUnique = Seq(Exists, Bang, Sp, p, Colon, Sp, Arr(r, Reg("R")), Comma, Sp, stat);
        var ratFunc = Call("RatFunc", Reg("Q"));
        Formula Embed(Formula polynomial) => Call("algebraMap", qx, ratFunc, polynomial);
        var reducedDenom = Call("RatFunc.denom", Div(Embed(nx), Embed(d)));
        var lcm = Call("Finset.lcm", Cast(Qualified("Finset.univ"), Call("Finset", r)),
            LambdaOf(x, r, reducedDenom));
        return Disp(Ring(Ex("D", qx, Ex("N", Arr(r, qx),
            And(All("a", Reg("R"), Imp(pos, Lt(D(0), dEval))),
                And(All("a", Reg("R"), Imp(range, existsUnique)),
                    And(All("a", Reg("R"), All("pi", Arr(r, Reg("R")),
                        Imp(And(range, stat), All("x", r, Eq(new Formula.Apply(p, [x]), ratio))))),
                        Call("Polynomial.Splits", lcm))))))));
    }

    private static Formula ProductMoment()
    {
        Formula k = F.Id("I"), i = F.Id("i"), x = F.Id("x"), p = F.Id("p");
        Formula s = F.Id("S"), a = F.Id("a"), pi = F.Id("pi"), c = F.Id("c");
        var mu = F.Id("mu");
        var prime = new Formula.Apply(p, [i]);
        var ring = Parenthesized(Seq(Prod, Underscore, Grp(Seq(i, InMacro, Sp, k)), Sp, Call("ZMod", prime)));
        var real = Reg("R");
        var nat = Reg("N");
        var uniform = Div(Cast(ProductOver(i, s, Cast(Sub(prime, D(1)), nat)), real),
            Cast(ProductOver(i, s, prime), real));
        var condition = Seq(Forall, Sp, i, InMacro, Sp, s, Comma, Sp,
            Rel(new Formula.Apply(x, [i]), FormulaRelationOperator.NotEqual, D(0)));
        var mass = SumOver(x, ring, Mul(new Formula.Apply(pi, [x]), Indicator(condition)));
        var equation = Eq(Mul(Sub(D(1), Mul(Sub(D(1), a), c)), mu), Mul(a, c));
        var identity = Let(c, real, uniform, Let(mu, real, mass, equation));
        return Disp(All("I", Seq(F.Id("Type"), Star), Seq(Instance(Call("Fintype", k)), Sp,
            Instance(Call("DecidableEq", k)), Sp, All("p", Arr(k, nat), Seq(
                Instance(All("i", k, Call("Fact", Call("Nat.Prime", prime)))), Sp,
                Instance(All("i", k, Call("NeZero", prime))), Sp,
                All("a", real, All("pi", Arr(ring, real), Imp(Call("Stationary", a, pi),
                    All("S", Call("Finset", k), identity)))))))));
    }
}
