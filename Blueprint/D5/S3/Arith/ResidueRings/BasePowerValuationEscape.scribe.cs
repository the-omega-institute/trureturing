using System.Linq;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.ResidueRings;

internal sealed class BasePowerValuationEscapeDocument : IScribeDocumentDefinition
{
    private static Formula V(string s) => F.Id(s);
    private static Formula P(Formula f) => Seq(Open, f, Close);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(V(name), [.. args]);
    private static Formula All(string x, Formula t, Formula body) =>
        Seq(Forall, Sp, P(Seq(V(x), Colon, Sp, t)), Comma, Sp, body);
    private static Formula Positive(Formula n, Formula body) =>
        Seq(Forall, Sp, OpenBracket, Call("NeZero", n), CloseBracket, Comma, Sp, body);
    private static Formula Eqn(Formula x, Formula y) => Seq(x, F.Eq, y);
    private static Formula If(Formula a, Formula b) =>
        new Formula.Logic(P(a), FormulaLogicOperator.Implies, P(b));
    private static Formula Both(Formula a, Formula b) =>
        new Formula.Logic(P(a), FormulaLogicOperator.And, P(b));
    private static Formula Equiv(Formula a, Formula b) => Seq(P(a), Sp, Iff, Sp, P(b));
    private static Formula Mul(Formula x, Formula y) => Seq(x, Cdot, Sp, y);
    private static Formula Pred(Formula x) => P(Seq(x, Minus, D(1)));
    private static Formula Nat => Seq(Mathbb, Grp(V("N")));
    private static Formula Z(Formula n) => Call("ZMod", n);
    private static Formula Or(Formula a, Formula b) =>
        new Formula.Logic(P(a), FormulaLogicOperator.Or, P(b));
    private static Formula AllOf(params Formula[] clauses) =>
        clauses.Reverse().Aggregate((b, a) => Both(a, b));
    private static Formula Le(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Less(Formula a, Formula b) => Seq(a, Lt, b);
    private static Formula Divides(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.Divides, b);
    private static Formula PlusOne(Formula x) => P(Seq(x, Plus, D(1)));
    private static Formula Power(Formula x) => new Formula.Power(B, x);
    private static Formula B => V("b");
    private static Formula K => V("k");
    private static Formula R => V("r");
    private static Formula I => V("i");
    private static Formula J => V("j");
    private static Formula X => V("x");
    private static Formula Y => V("y");
    private static Formula N => Power(K);
    private static Formula Q => Power(R);
    private static Formula Gap => P(Seq(K, Minus, R));
    private static Formula M => Power(Gap);
    private static Formula C => Call("carryMixed", B, K, R);
    private static Formula T(Formula k) => Call("valuationTower", B, k);
    private static Formula Full(Formula c) => Call("fullIndexSet", c);
    private static Formula Escape(Formula c) => Call("escapeNumerator", c, Full(c));
    private static Formula Test(Formula i, Formula x) => Divides(Power(i), Call("val", x));
    private static Formula Domain(Formula s) => All("b", Nat, All("k", Nat, Positive(B, s)));
    private static Formula MixedDomain(Formula s) => Domain(All("r", Nat, s));
    private static Formula Pair(Formula body) => All("x", Z(N), All("y", Z(N), body));
    private static Formula Low(Formula x) => Call("residue", Q, Call("val", x));
    private static Formula Kernel(Formula c, Formula i, Formula eq) =>
        Pair(Equiv(Call("agrees", Call("primitives", Call("theoremAt", c, i)), X, Y), eq));
    private static Formula Bit(Formula x) => Test(PlusOne(Call("val", J)), x);
    private static Formula Bits => Equiv(Bit(X), Bit(Y));
    private static Formula Tower() =>
        Domain(All("j", Call("Fin", K), Kernel(T(K), J, Bits)));
    private static Formula Mixed() => MixedDomain(Both(
        Kernel(C, V("false"), Eqn(Low(X), Low(Y))),
        Kernel(C, V("true"), All("j", Call("Fin", K), Bits))));
    private static Formula Numerator(Formula n) =>
        Mul(Pred(n), P(Seq(Mul(Pred(B), n), Minus, D(2))));
    private static Formula Quotient(Formula n) => new Formula.Fraction(Numerator(n), PlusOne(B));
    private static Formula Size(Formula condition) => Call("card",
        Seq(OpenBrace, X, Colon, Sp, Z(N), Sp, Mid, Sp, condition, CloseBrace));
    private static Formula TowerLaw()
    {
        var e = Escape(T(K));
        var layer = Both(Test(J, X), Seq(Neg, Sp, P(Test(PlusOne(J), X))));
        var count = Mul(Pred(B), Power(Seq(K, Minus, D(1), Minus, J)));
        var zero = Or(Eqn(B, D(1)), Or(Eqn(K, D(0)), Both(Eqn(K, D(1)), Eqn(B, D(2)))));
        return Domain(AllOf(Eqn(e, Quotient(N)), Eqn(Mul(PlusOne(B), e), Numerator(N)),
            Divides(PlusOne(B), Numerator(N)), Equiv(Eqn(e, D(0)), zero),
            All("j", Nat, If(Less(J, K), Eqn(Size(layer), count))),
            Eqn(Size(Eqn(X, D(0))), D(1))));
    }
    private static Formula Completion()
    {
        var bundle = V("B");
        var pairs = Seq(OpenBrace, V("z"), Sp, InMacro, Sp, Call("escapePairs", C, Full(C)),
            Sp, Mid, Sp, Call("agrees", bundle, Call("fst", V("z")), Call("snd", V("z"))),
            CloseBrace);
        var separate = If(Call("agrees", bundle, X, Y), Eqn(X, Y));
        var nonzero = Pair(If(Eqn(Low(X), Low(Y)), If(Seq(Neg, Sp, P(Test(R, X))), separate)));
        var upper = All("i", Nat, If(Less(R, I), If(Le(I, K), Equiv(Test(I, X), Test(I, Y)))));
        var zero = Pair(If(Test(R, X), If(Test(R, Y), If(upper, separate))));
        return All("B", Call("PrimitiveBundle", Z(N)),
            Equiv(Eqn(Call("card", pairs), D(0)), Both(nonzero, zero)));
    }
    private static Formula Tradeoff()
    {
        var baseCount = Mul(Mul(Pred(Q), M), Pred(M));
        var low = Call("escapeNumerator", C, Call("without", C, V("true")));
        var square = Power(Mul(D(2), Gap));
        Formula Gain(string flag) => Call("uniqueCaptureCount", C, V(flag));
        var binary = AllOf(Eqn(K, PlusOne(R)), Eqn(R, D(0)), Eqn(B, D(2)));
        var zero = Or(Eqn(B, D(1)), Or(Eqn(R, K), binary));
        var threshold = AllOf(Less(D(1), B), Less(D(0), R), Less(R, K),
            Or(Less(D(1), R), Less(D(2), B)));
        return MixedDomain(If(Le(R, K), AllOf(
            Eqn(Escape(C), Seq(baseCount, Plus, Quotient(M))),
            Eqn(low, Mul(N, Pred(M))),
            Eqn(Escape(C), Seq(baseCount, Plus, Escape(T(Gap)))),
            Eqn(Mul(PlusOne(B), Gain("true")), Mul(D(2), Pred(square))),
            Eqn(Gain("false"), Mul(square, Escape(T(R)))),
            Equiv(Eqn(Escape(C), D(0)), zero),
            Equiv(Call("CatalogIrredundant", C), threshold), Completion())));
    }
    private static DocumentBlock Item(string name, string title, Formula statement,
        string prose, DescribeRole role = DescribeRole.Definition) =>
        Describe.Lean(DescribeId.Create("base-power-escape-" +
                name.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create("D5/S3/Arith/ResidueRings/BasePowerValuationEscape." + name),
            H(title), StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The low digits settle every divisibility test except on the zero residue. "
        + "That fiber contains a shorter copy of the original tower.",
        H("What do low digits add to divisibility depth?"), Blocks(
            Paragraph(Text("Choose any positive integer base b and a depth k. "
                + "Each state has a canonical representative from zero through the modulus "
                + "minus one. Escape counts ordered pairs of distinct states with identical "
                + "observations. All subtractions on natural numbers stop at zero.")),
            Item("valuationTower", "One test at each power", Tower(),
                "Index j ranges over the k positions starting at zero. Its Boolean value "
                + "records divisibility by the power with exponent j plus one. The true "
                + "answers form an initial segment. Only zero passes all tests, including "
                + "when the arena has a single state."),
            Item("carryMixed", "Two ways to read the same digits", Mixed(),
                "The false index returns the representative reduced modulo the rth power. "
                + "The true index returns the vector of all k answers. The two kernels "
                + "are defined even when the requested truncation exceeds the depth."),
            Item("valuation_tower_escape", "The first test that separates a pair", TowerLaw(),
                "At depth j below k, subtract the number of multiples of the next power "
                + "from the number of multiples of the current one. The difference counts "
                + "states of exact depth j. Pair each of these with any multiple of the next "
                + "power in either order. Those pairs first separate at test j. Summing "
                + "the geometric progression removes every separated pair exactly once. "
                + "The numerator is divisible by b plus one. No primality assumption enters.",
                DescribeRole.Theorem),
            Item("carry_valuation_tradeoff", "The zero residue and the upper quotient",
                Tradeoff(),
                "All low residues admit equally many upper quotients. Off zero, the residue "
                + "already determines depth. At zero, dividing out the retained power leaves "
                + "a tower of depth k minus r. This gives the two expressions for joint "
                + "escape. Deleting the low digits restores the collisions of the short "
                + "depth r tower with two independent upper quotients. One binary digit "
                + "is already determined by the first divisibility test. At r equal to zero "
                + "the low observation is constant in every base. A further bundle with "
                + "finite index in any universe must separate each nonzero residue fiber "
                + "and each equal-depth part of the zero fiber. Reading the upper quotient "
                + "suffices by the quotient and remainder identity.",
                DescribeRole.Theorem))));
}
