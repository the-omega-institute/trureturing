using System.Linq;
using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry;

internal sealed class JohnsonRaviTwentyCertificateDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviTwentyCertificate";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Deficit and occupancy bounds for twenty shifts", H("Deficit and occupancy bounds for twenty shifts"),
        Blocks(
            Claim("johnson-ravi-twenty-twentydeficit", "twentyDeficit",
                "The twenty-shift deficit", DeficitDefinition(),
                "The value of a residue is its natural representative. Natural subtraction truncates at zero. " +
                "OmittedMin is the maximum of the two omitted-shift lower bounds.", DescribeRole.Definition),
            Claim("johnson-ravi-twenty-twenty-increment", "twenty_increment",
                "Increase from nineteen to twenty shifts", Increment(),
                "Cyclic distance is the smaller of the natural representative and its distance from twenty-seven. " +
                "The deficit increase is that distance capped at nine."),
            Claim("johnson-ravi-twenty-subadditive", "subadditive",
                "Subadditivity of the deficit", Subadditive(),
                "Addition inside the deficit is in the residue group, and the bound on the right is in the naturals."),
            Claim("johnson-ravi-twenty-formula", "formula",
                "The score formula in terms of the remainder", ScoreFormula(),
                "The residue cast on the left is reduction modulo twenty-seven. All other arithmetic is in the naturals."),
            Claim("johnson-ravi-twenty-cube-upper", "cube_upper",
                "The twenty-shift cube bound", CubeUpper(),
                "Cube is the three-dimensional ternary vector space. CountTriples counts ordered triples with shift in D and both points in C."),
            Claim("johnson-ravi-twenty-residue-attainment", "residue_attainment",
                "Initial segments attain the residue bound", Attainment(),
                "Initial(k) contains the cube points p with 9 times the representative of p.2 plus 3 times that of p.1.1 plus that of p.1.2 less than k. The construction uses the same twenty shifts for every residue."),
            Claim("johnson-ravi-twenty-lastlocal", "lastLocal",
                "The nineteen-prefix contribution of three slices", LastLocal(),
                "Val takes the natural representative of a finite index, and Residue reduces a natural number modulo twenty-seven.", DescribeRole.Definition),
            Claim("johnson-ravi-twenty-last-prefix-impossible", "last_prefix_impossible",
                "The nineteen-shift prefix cannot violate the bound", LastPrefix(),
                "TripleResidue is the sum of the three representatives reduced modulo twenty-seven. " +
                "Spread is their maximum minus their minimum. The horizontal budget covers the sum of the nineteen-prefix contributions."),
            Claim("johnson-ravi-twenty-profilerows", "profileRows",
                "The surviving aggregate rows", Rows(),
                "The five entries are prefix size, cyclic distance, directional cap, total spread and the horizontal lower bound. " +
                "The expression is a list in source order.", DescribeRole.Definition),
            Claim("johnson-ravi-twenty-aggregate-profiles", "aggregate_profiles",
                "A strict violation forces one of the aggregate rows", Aggregate(),
                "TripleHorizontal is the refined horizontal deficit from the eighteen-shift certificate at prefix size s and cap q. " +
                "The finite-family potential is bounded by h, and its lower bound supplies a row whose last entry is at most h."),
            Claim("johnson-ravi-twenty-allowedoccupancy", "allowedOccupancy",
                "The Boolean test for allowed occupancy", Allowed(),
                "Matches compares the sum, minimum and maximum. For a sorted triple these determine the multiset of occupancies. " +
                "The shape table is ordered from top to bottom and uses the first matching row. " +
                "The symbol \u2217 matches any value in its own argument position. An empty or full triple passes in either orientation.", DescribeRole.Definition),
            Claim("johnson-ravi-twenty-forced-occupancy", "forced_occupancy",
                "Each marked fiber passes the occupancy test", Forced(),
                "The bounds on the selected fiber and its complement in the index set use the same total residue, spread and horizontal budget as the aggregate row."),
            Claim("johnson-ravi-twenty-sliceshape", "SliceShape",
                "The minimum and maximum of three slices", Shape(),
                "Only the minimum and maximum of the three natural occupancies are specified.", DescribeRole.Definition),
            Claim("johnson-ravi-twenty-partialpattern", "PartialPattern",
                "The small-residue partial-fiber pattern", Pattern(),
                "The residues five and eight impose no additional minimum or maximum in this predicate.", DescribeRole.Definition),
            Claim("johnson-ravi-twenty-occupancy-data", "occupancy_data",
                "Occupancy in the smaller orientation", OccupancyData(),
                "A row and a successful occupancy test give an empty fiber, a full fiber, or a partial fiber of size m with spread f and the specified pattern."),
            Claim("johnson-ravi-twenty-row-data", "row_data",
                "Consequences of a surviving row", RowData(),
                "Every row has positive spread. The larger three listed residues supply the additional cap and budget equalities."),
            Claim("johnson-ravi-twenty-last", "last", "Nineteen-prefix residue potential", LastPotential(),
                "LastRows is the checked two-dimensional array indexed by spread and natural residue. The outer lookup defaults to the empty array and the inner lookup defaults to 1000.", DescribeRole.Definition),
            Claim("johnson-ravi-twenty-last-sum", "last_sum", "Nineteen-prefix family potential lower bound", LastSum(),
                "The same finite index set supplies both the total residue and the total spread."))));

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
    private static Formula Deficit(Formula r) => Call("DeficitTwenty", r);
    private static Formula Row(Formula s, Formula m, Formula q, Formula f, Formula low) =>
        InSet(Tuple(s, m, q, f, low), V("ProfileRows"));

    private static Formula DeficitDefinition()
    {
        Formula r = V("r"), m = Val(r);
        return All(r, Residues, Equal(Deficit(r),
            Subtract(Add(Multiply(N(20), m), Multiply(N(7), Omitted(m))), Square(m))));
    }

    private static Formula Increment()
    {
        Formula r = V("r");
        return All(r, Residues, Equal(Deficit(r),
            Add(Call("DeficitNineteen", r), Call("min", Distance(r), N(9)))));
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
        return All(t, Nat, Equal(Subtract(Multiply(N(20), t), Deficit(Residue(t))),
            Subtract(Add(Multiply(N(20), Subtract(t, m)), Square(m)), Multiply(N(7), omitted))));
    }

    private static Formula CubeUpper()
    {
        Formula shifts = V("D"), points = V("C"), size = Call("card", points);
        return All(Join(Comma, shifts, points), Finset(Cube),
            If(Equal(Call("card", shifts), N(20)),
                AtMost(Add(Call("CountTriples", shifts, points), Deficit(Residue(size))), Multiply(N(20), size))));
    }

    private static Formula Attainment()
    {
        Formula r = V("r"), size = Val(r), points = Call("Initial", size);
        return All(r, Residues, And(Equal(Call("card", points), size),
            Equal(Add(Call("CountTriples", Call("Initial", N(20)), points), Deficit(r)), Multiply(N(20), size))));
    }

    private static Formula LastLocal()
    {
        Formula a = V("a"), b = V("b"), c = V("c");
        return All(Join(Comma, a, b, c), Occupancy, Equal(Call("LastLocal", a, b, c),
            Add(Call("DeficitNineteen", Residue(Val(a))), Call("DeficitNineteen", Residue(Val(b))),
                Call("DeficitNineteen", Residue(Val(c))))));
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
        Formula cap = AtMost(Add(q, N(1)), Call("min", Distance(r), N(9)));
        Formula budget = AtMost(h, Multiply(last ? N(18) : Subtract(s, N(1)), q));
        Formula total = last ? Add(h, q) : Add(h, Multiply(Subtract(N(20), s), q));
        Formula strict = Less(total, Deficit(r));
        Formula premises = And(residue, horizontal, spread, AtMost(f, q), cap, budget, strict);
        Formula conclusion = last ? V("False")
            : marked ? All(j, type, If(InSet(j, indices),
                Equal(Call("AllowedOccupancy", s, r, f, Call("a", j), Call("b", j), Call("c", j)), V("true"))))
            : SuchThat(low, Nat, And(AtMost(low, h), Row(s, Distance(r), q, f, low)));
        return All(type, V("Type"), All(indices, Finset(type),
            All(Join(Comma, a, b, c), Arrow(type, Occupancy),
                All(last ? Join(Comma, q, h, f) : Join(Comma, s, q, h, f), Nat,
                    All(r, Residues, If(last ? premises : And(InSet(s, sizes), premises), conclusion))))));
    }

    private static Formula Rows()
    {
        Formula RowValues(params long[] values) => Tuple(values.Select(N).ToArray());
        return Equal(V("ProfileRows"), List(
            RowValues(7, 5, 4, 3, 22), RowValues(7, 5, 4, 4, 22),
            RowValues(7, 8, 5, 5, 30), RowValues(7, 12, 6, 6, 36),
            RowValues(9, 5, 4, 4, 30), RowValues(9, 8, 5, 5, 40), RowValues(9, 12, 6, 6, 48),
            RowValues(11, 5, 4, 4, 38), RowValues(11, 8, 5, 5, 50), RowValues(11, 11, 8, 8, 40),
            RowValues(11, 12, 6, 6, 60), RowValues(11, 13, 7, 7, 54)));
    }

    private static Formula Extremes(Formula a, Formula b, Formula c, Formula lo, Formula hi) =>
        And(Equal(Call("min", a, Call("min", b, c)), lo),
            Equal(Call("max", a, Call("max", b, c)), hi));

    private static Formula Allowed()
    {
        Formula s = V("s"), r = V("r"), f = V("f"), a = V("a"), b = V("b"), c = V("c");
        Formula x = V("x"), y = V("y"), z = V("z");
        Formula shapes = Call("Shapes", s, Distance(r), f);
        Formula Matches(Formula p, Formula q, Formula t) =>
            Call("Matches", p, q, t, Tuple(x, y, z));
        Formula match = All(Join(Comma, a, b, c, x, y, z), Nat,
            Join(Iff, Matches(a, b, c),
                And(Equal(Add(a, b, c), Add(x, y, z)), Extremes(a, b, c, x, z))));
        Formula smaller = And(AtMost(Val(r), N(13)), Matches(Val(a), Val(b), Val(c)));
        Formula larger = And(Less(N(13), Val(r)),
            Matches(Subtract(N(27), Val(a)), Subtract(N(27), Val(b)), Subtract(N(27), Val(c))));
        Formula partial = SuchThat(Join(Comma, x, y, z), Nat,
            And(InSet(Tuple(x, y, z), shapes), Parenthesized(Or(smaller, larger))));
        Formula predicate = Or(
            And(Equal(Val(a), N(0)), Equal(Val(b), N(0)), Equal(Val(c), N(0))),
            And(Equal(Val(a), N(27)), Equal(Val(b), N(27)), Equal(Val(c), N(27))),
            partial);
        Formula test = All(Join(Comma, s, f), Nat, All(r, Residues, All(Join(Comma, a, b, c), Occupancy,
            Join(Iff, Equal(Call("AllowedOccupancy", s, r, f, a, b, c), V("true")), predicate))));
        return new Formula.Aligned([test, match, .. ShapeRows()]);
    }

    private static Formula[] ShapeRows()
    {
        Formula any = Star;
        Formula Entry(Formula s, long r, long f, params Formula[] shapes) =>
            Equal(Call("Shapes", s, N(r), N(f)), List(shapes));
        Formula Triple(long a, long b, long c) => Tuple(N(a), N(b), N(c));
        return [
            Entry(N(7), 5, 3, Triple(0, 2, 3)),
            Entry(any, 5, 4, Triple(0, 1, 4)),
            Entry(N(7), 8, 5, Triple(0, 3, 5), Triple(1, 1, 6)),
            Entry(any, 8, 5, Triple(1, 1, 6)),
            Entry(N(11), 11, 8, Triple(1, 1, 9)),
            Entry(N(11), 12, 6, Triple(0, 6, 6), Triple(2, 2, 8)),
            Entry(any, 12, 6, Triple(0, 6, 6)),
            Entry(N(11), 13, 7, Triple(2, 2, 9)),
            Equal(Call("Shapes", any, any, any), List())
        ];
    }

    private static Formula Shape()
    {
        Formula a = V("a"), b = V("b"), c = V("c"), lo = V("lo"), hi = V("hi");
        return All(Join(Comma, a, b, c, lo, hi), Nat,
            Join(Iff, Call("SliceShape", a, b, c, lo, hi), Extremes(a, b, c, lo, hi)));
    }

    private static Formula Pattern()
    {
        Formula m = V("m"), a = V("a"), b = V("b"), c = V("c");
        Formula S(long lo, long hi) => Call("SliceShape", a, b, c, N(lo), N(hi));
        return All(Join(Comma, m, a, b, c), Nat,
            Join(Iff, Call("PartialPattern", m, a, b, c),
                Or(Equal(m, N(5)), Equal(m, N(8)), And(Equal(m, N(11)), S(1, 9)),
                    And(Equal(m, N(12)), Parenthesized(Or(S(0, 6), S(2, 8)))),
                    And(Equal(m, N(13)), S(2, 9)))));
    }

    private static Formula OccupancyData()
    {
        Formula s = V("s"), m = V("m"), q = V("q"), f = V("f"), low = V("low");
        Formula a = V("a"), b = V("b"), c = V("c"), size = Add(Val(a), Val(b), Val(c));
        return All(Join(Comma, s, m, q, f, low), Nat, All(Join(Comma, a, b, c), Occupancy,
            If(And(Row(s, m, q, f, low),
                    Equal(Call("AllowedOccupancy", s, Residue(m), f, a, b, c), V("true"))),
                Or(Equal(size, N(0)), Equal(size, N(81)), Parenthesized(And(Equal(size, m),
                    Equal(Call("Spread", Val(a), Val(b), Val(c)), f),
                    Call("PartialPattern", m, Val(a), Val(b), Val(c))))))));
    }

    private static Formula RowData()
    {
        Formula s = V("s"), m = V("m"), q = V("q"), f = V("f"), low = V("low");
        Formula Cases(long value, Formula result) => Parenthesized(If(Equal(m, N(value)), result));
        return All(Join(Comma, s, m, q, f, low), Nat, If(Row(s, m, q, f, low),
            And(Less(N(0), f),
                Parenthesized(Or(new long[] { 5, 8, 11, 12, 13 }.Select(v => Equal(m, N(v))).ToArray())),
                Cases(12, And(Equal(q, N(6)), Equal(low, Multiply(Subtract(s, N(1)), q)))),
                Cases(11, And(Equal(s, N(11)), Equal(q, N(8)), Equal(low, N(40)))),
                Cases(13, And(Equal(s, N(11)), Equal(q, N(7)), Equal(low, N(54)))))));
    }

    private static Formula LastPotential()
    {
        Formula r = V("r"), f = V("f");
        return All(r, Residues, All(f, Nat,
            Equal(Call("Last", r, f), Call("GetD", Call("GetD", V("LastRows"), f, List()), Val(r), N(1000)))));
    }

    private static Formula LastSum()
    {
        Formula type = V("T"), indices = V("I"), a = V("a"), b = V("b"), c = V("c"), i = V("i");
        Formula ai = Call("a", i), bi = Call("b", i), ci = Call("c", i);
        Formula residue = Prescribed(i, indices, Call("TripleResidue", ai, bi, ci));
        Formula spread = Prescribed(i, indices, Call("Spread", Val(ai), Val(bi), Val(ci)));
        return All(type, V("Type"), All(indices, Finset(type), All(Join(Comma, a, b, c), Arrow(type, Occupancy),
            If(AtMost(spread, N(8)), AtMost(Call("Last", residue, spread), Prescribed(i, indices, Call("LastLocal", ai, bi, ci)))))));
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
