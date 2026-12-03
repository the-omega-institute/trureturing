using System.Linq;
using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry;

internal sealed class JohnsonRaviTwentyOneCertificateDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviTwentyOneCertificate";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Deficit and occupancy bounds for twenty-one shifts", H("Deficit and occupancy bounds for twenty-one shifts"),
        Blocks(
            Claim("johnson-ravi-twenty-one-twentyonedeficit", "twentyOneDeficit",
                "The twenty-one-shift deficit", DeficitDefinition(),
                "The natural representative of a residue is used and subtraction truncates at zero.", DescribeRole.Definition),
            Claim("johnson-ravi-twenty-one-increment", "increment",
                "Increase from twenty to twenty-one shifts", Increment(),
                "The increment is the cyclic distance capped at nine."),
            Claim("johnson-ravi-twenty-one-subadditive", "subadditive",
                "Cyclic subadditivity", Subadditive(),
                "Addition inside the deficit takes place modulo twenty-seven."),
            Claim("johnson-ravi-twenty-one-formula", "formula",
                "The exact score formula", ScoreFormula(),
                "Residue reduces a natural number modulo twenty-seven."),
            Claim("johnson-ravi-twenty-one-even", "even",
                "Evenness of the deficit", Parity(),
                "This supplies the two-unit strict margin at an odd number of shifts."),
            Claim("johnson-ravi-twenty-one-neg", "neg",
                "Symmetry of the deficit", Negation(),
                "Negation is in the cyclic residue group."),
            Claim("johnson-ravi-twenty-one-residue-attainment", "residue_attainment",
                "Initial segments attain the residue count", Attainment(),
                "Initial(k) is the base-three initial segment of the cube."),
            Claim("johnson-ravi-twenty-one-profilerows", "profileRows",
                "Surviving aggregate rows", Rows(),
                "The entries are prefix size, smaller residue, cap, spread and horizontal lower bound.", DescribeRole.Definition),
            Claim("johnson-ravi-twenty-one-last-prefix-impossible", "last_prefix_impossible",
                "Nineteen-shift prefix exclusion", LastPrefix(),
                "The verified table excludes every possible nineteen-shift prefix in a strict violation."),
            Claim("johnson-ravi-twenty-one-aggregate-profiles", "aggregate_profiles",
                "Aggregate row reduction", Aggregate(),
                "The verified finite family lower bound implies membership in the row table."),
            Claim("johnson-ravi-twenty-one-partialpattern", "PartialPattern",
                "Partial fiber occupancies", Pattern(),
                "The pattern specifies the total, minimum and maximum of the three slices.", DescribeRole.Definition),
            Claim("johnson-ravi-twenty-one-forced-occupancy", "forced_occupancy",
                "Forced occupancy in every fiber", Forced(),
                "The chosen fiber is empty, full or one of the partial patterns."))));

    private static DocumentBlock.Describe Claim(string id, string name, string title, Formula statement,
        string explanation, DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + name),
            H(title), StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), role);

    private static Formula Residues => Call("ZMod", N(27));
    private static Formula Occupancy => Call("Fin", N(28));
    private static Formula Cube => V("Cube");
    private static Formula Val(Formula value) => Call("val", value);
    private static Formula Residue(Formula value) => Call("Residue", value);
    private static Formula Distance(Formula r) =>
        Call("min", Val(r), Subtract(N(27), Val(r)));
    private static Formula Omitted(Formula m) =>
        Call("max", Subtract(m, N(9)), Subtract(Multiply(N(2), m), N(27)));
    private static Formula Deficit(Formula r) => Call("DeficitTwentyOne", r);
    private static Formula Row(Formula s, Formula m, Formula q, Formula f, Formula low) =>
        InSet(Tuple(s, m, q, f, low), V("ProfileRows"));

    private static Formula DeficitDefinition()
    {
        Formula r = V("r"), m = Val(r);
        return All(r, Residues, Equal(Deficit(r),
            Subtract(Add(Multiply(N(21), m), Multiply(N(6), Omitted(m))), Square(m))));
    }

    private static Formula Increment()
    {
        Formula r = V("r");
        return All(r, Residues, Equal(Deficit(r),
            Add(Call("DeficitTwenty", r), Call("min", Distance(r), N(9)))));
    }

    private static Formula Subadditive()
    {
        Formula r = V("r"), t = V("t");
        return All(Join(Comma, r, t), Residues,
            AtMost(Deficit(Add(r, t)), Add(Deficit(r), Deficit(t))));
    }

    private static Formula ScoreFormula()
    {
        Formula t = V("t"), m = Call("mod", t, N(27));
        Formula omitted = Call("max", N(0), Omitted(m));
        return All(t, Nat, Equal(Subtract(Multiply(N(21), t), Deficit(Residue(t))),
            Subtract(Add(Multiply(N(21), Subtract(t, m)), Square(m)), Multiply(N(6), omitted))));
    }

    private static Formula Parity() => All(V("r"), Residues, Call("Even", Deficit(V("r"))));

    private static Formula Negation() => All(V("r"), Residues, Equal(Deficit(Seq(Minus, V("r"))), Deficit(V("r"))));

    private static Formula Attainment()
    {
        Formula r = V("r"), size = Val(r), points = Call("Initial", size);
        return All(r, Residues, And(Equal(Call("card", points), size),
            Equal(Add(Call("CountTriples", Call("Initial", N(21)), points), Deficit(r)), Multiply(N(21), size))));
    }

    private static Formula LastPrefix() => PrefixStatement(last: true, marked: false);
    private static Formula Aggregate() => PrefixStatement(last: false, marked: false);
    private static Formula Forced() => PrefixStatement(last: false, marked: true);

    private static Formula PrefixStatement(bool last, bool marked)
    {
        Formula type = V("T"), indices = V("I"), i = V("i"), j = V("j");
        Formula a = V("a"), b = V("b"), c = V("c");
        Formula s = V("s"), q = V("q"), h = V("h"), f = V("f"), r = V("r"), low = V("low");
        Formula ai = Call("a", i), bi = Call("b", i), ci = Call("c", i);
        Formula sizes = Seq(OpenBrace, Join(Comma, N(7), N(9), N(11), N(13), N(15), N(17)), CloseBrace);
        Formula local = last ? Call("LastLocal", ai, bi, ci) : Call("TripleHorizontal", s, q, ai, bi, ci);
        Formula residue = Equal(Prescribed(i, indices, Call("TripleResidue", ai, bi, ci)), r);
        Formula horizontal = AtMost(Prescribed(i, indices, local), h);
        Formula spread = Equal(Prescribed(i, indices, Call("Spread", Val(ai), Val(bi), Val(ci))), f);
        Formula cap = AtMost(Add(q, N(2)), Call("min", Distance(r), N(9)));
        Formula budget = AtMost(h, Multiply(last ? N(18) : Subtract(s, N(1)), q));
        Formula total = last ? Add(h, Multiply(N(2), q), N(2)) : Add(h, Multiply(Subtract(N(21), s), q), N(2));
        Formula strict = AtMost(total, Deficit(r));
        Formula premises = And(residue, horizontal, spread, AtMost(f, q), cap, budget, strict);
        Formula conclusion = last ? V("False")
            : marked ? All(j, type, If(InSet(j, indices),
                Parenthesized(Or(Equal(Add(Val(Call("a", j)), Val(Call("b", j)), Val(Call("c", j))), N(0)),
                    Equal(Add(Val(Call("a", j)), Val(Call("b", j)), Val(Call("c", j))), N(81)),
                    Call("PartialPattern", s, Val(r), Val(Call("a", j)), Val(Call("b", j)), Val(Call("c", j)))))))
            : SuchThat(low, Nat, And(AtMost(low, h), Row(s, Distance(r), q, f, low)));
        return All(type, V("Type"), All(indices, Finset(type),
            All(Join(Comma, a, b, c), Arrow(type, Occupancy),
                All(last ? Join(Comma, q, h, f) : Join(Comma, s, q, h, f), Nat,
                    All(r, Residues, If(last ? premises : marked ? And(AtMost(Val(r), N(13)), InSet(s, sizes), premises) : And(InSet(s, sizes), premises), conclusion))))));
    }

    private static Formula Rows()
    {
        Formula RowValues(params long[] values) => Tuple(values.Select(N).ToArray());
        return Equal(V("ProfileRows"), List(
            RowValues(7, 8, 5, 5, 30), RowValues(7, 11, 6, 6, 36), RowValues(7, 12, 6, 6, 36),
            RowValues(9, 8, 5, 5, 40), RowValues(9, 11, 6, 6, 48), RowValues(9, 12, 6, 6, 48),
            RowValues(11, 8, 5, 5, 50), RowValues(11, 10, 7, 7, 44), RowValues(11, 11, 6, 6, 60),
            RowValues(11, 12, 6, 6, 60), RowValues(11, 13, 7, 7, 54)));
    }

    private static Formula Extremes(Formula a, Formula b, Formula c, Formula lo, Formula hi) =>
        And(Equal(Call("min", a, Call("min", b, c)), lo),
            Equal(Call("max", a, Call("max", b, c)), hi));

    private static Formula Pattern()
    {
        Formula s = V("s"), m = V("m"), a = V("a"), b = V("b"), c = V("c");
        Formula Size(long total) => Equal(Add(a, b, c), N(total));
        Formula Shape(long lo, long hi) => Parenthesized(Extremes(a, b, c, N(lo), N(hi)));
        return All(Join(Comma, s, m, a, b, c), Nat,
            Join(Iff, Call("PartialPattern", s, m, a, b, c), Parenthesized(Or(
                Parenthesized(And(Equal(m, N(8)), Size(8), Parenthesized(Or(Shape(1, 6), Parenthesized(And(Equal(s, N(7)), Shape(0, 5))))))),
                Parenthesized(And(Equal(m, N(10)), Size(10), Shape(1, 8))),
                Parenthesized(And(Equal(m, N(11)), Size(11), Shape(0, 6))),
                Parenthesized(And(Equal(m, N(12)), Size(12), Parenthesized(Or(Shape(0, 6), Parenthesized(And(Equal(s, N(11)), Shape(2, 8))))))),
                Parenthesized(And(Equal(m, N(13)), Parenthesized(Or(Parenthesized(And(Size(13), Shape(2, 9))), Parenthesized(And(Size(67), Shape(20, 27)))))))))));
    }

    private static Formula V(string name) => F.Id(name);
    private static Formula N(long value) => Num(value);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(V(name))), [.. args]);
    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula Join(Formula separator, params Formula[] values) =>
        Seq(values.SelectMany((value, index) =>
            index == 0 ? new[] { value } : new[] { Sp, separator, Sp, value }).ToArray());
    private static Formula All(Formula variables, Formula type, Formula body) =>
        Seq(Forall, Sp, variables, Colon, Sp, type, Comma, Sp, body);
    private static Formula SuchThat(Formula variable, Formula type, Formula body) =>
        Seq(Exists, Sp, variable, Colon, Sp, type, Comma, Sp, body);
    private static Formula If(Formula premise, Formula conclusion) => Join(Implies, premise, conclusion);
    private static Formula And(params Formula[] clauses) => Join(Land, clauses);
    private static Formula Or(params Formula[] clauses) => Join(Lor, clauses);
    private static Formula Equal(Formula left, Formula right) => Join(Eq, left, right);
    private static Formula AtMost(Formula left, Formula right) => Join(Leq, left, right);
    private static Formula Less(Formula left, Formula right) => Join(Lt, left, right);
    private static Formula Add(params Formula[] terms) => Join(Plus, terms);
    private static Formula Subtract(Formula left, Formula right) =>
        Parenthesized(Join(Minus, left, right));
    private static Formula Multiply(Formula left, Formula right) => Join(Cdot, left, right);
    private static Formula Square(Formula term) => new Formula.Power(term, N(2));
    private static Formula InSet(Formula item, Formula set) => Join(InMacro, item, set);
    private static Formula Tuple(params Formula[] entries) => Parenthesized(Join(Comma, entries));
    private static Formula List(params Formula[] entries) => Seq(OpenBracket, Join(Comma, entries), CloseBracket);
    private static Formula Finset(Formula type) => Call("Finset", type);
    private static Formula Arrow(Formula domain, Formula codomain) => new Formula.TypeArrow(domain, codomain);
    private static Formula Nat => Seq(Mathbb, Grp(V("N")));
    private static Formula Prescribed(Formula i, Formula indices, Formula term) =>
        Seq(new Formula.Subscript(Sum, InSet(i, indices)), Sp, Parenthesized(term));
}
