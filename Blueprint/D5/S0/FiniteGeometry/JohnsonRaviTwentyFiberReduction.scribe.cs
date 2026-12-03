using System.Linq;
using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry;

internal sealed class JohnsonRaviTwentyFiberReductionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviTwentyFiberReduction";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Transport through four-dimensional fibers", H("Transport through four-dimensional fibers"),
        Blocks(
            Claim("johnson-ravi-twenty-with-full-transverse-coordinates", "with_full_transverse_coordinates",
                "Transverse coordinates with the full shift map", Transfer(),
                "Ambient(n) is the n-dimensional ternary vector space. The ground field F has three elements and Cube is its third power. " +
                "Horizontal(D) is the set of shifts (p,0) for p in D. Lift(e,p) sends p to the inverse image of (p,0), " +
                "and Fiber(e,B,i) takes the section of e(B) at i. First, Second and Third are the three standard cube directions. " +
                "The continuation K is stated for every finite index subspace and every candidate coordinate map " +
                "satisfying the displayed constraints. The adapter uses the direction-aware theorem to supply a map."),
            Claim("johnson-ravi-twenty-with-full-transverse-coordinates-and-direction",
                "with_full_transverse_coordinates_and_direction",
                "Transverse coordinates with a specified transverse direction", Transfer(includeDirection: true),
                "The ambient sets, basis, and prefix comparisons are those of the coordinate transfer above. "
                + "The continuation also receives the identity e(z) = ((0,1),0) for the same W, e, and D. "
                + "The direction z maps to the unit in the transverse field coordinate, with zero cube "
                + "coordinate and zero W-coordinate. Residue sums are computed in ZMod 27."),
            Claim("johnson-ravi-twenty-unique-partial", "unique_partial",
                "The occupancy constraints leave one partial fiber", UniquePartial(),
                "The three functions record the cardinalities of the sections at levels zero, one and two. " +
                "The partial fiber contributes all positive spread; each other fiber is empty or is the full four-dimensional space."),
            Claim("johnson-ravi-twenty-close-ambient-partial", "close_ambient_partial",
                "The local bound closes the ambient partial-fiber case", AmbientClose(),
                "Every shift in A has loss below both gaps between the partial fiber and an extreme fiber. " +
                "Consequently these shifts preserve the transverse index. The local loss identity and injectivity carry the capped " +
                "prefix and the total deficit to the partial fiber, where the bound applies."))));

    private static DocumentBlock.Describe Claim(string id, string name, string title, Formula statement,
        string explanation, DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + name),
            H(title), StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), role);

    private static Formula Field => V("F");
    private static Formula Cube => V("Cube");
    private static Formula CubeProduct => Join(Times, Cube, Field);
    private static Formula Ambient(Formula n) => Call("Ambient", n);
    private static Formula Subspaces(Formula ambient) => Call("Submodule", Field, ambient);
    private static Formula Coordinates(Formula ambient, Formula w) =>
        Call("AddIso", ambient, Join(Times, Parenthesized(CubeProduct), w));
    private static Formula Card(Formula value) => Call("card", value);
    private static Formula Overlap(Formula points, Formula shift) => Call("Overlap", points, shift);
    private static Formula Loss(Formula points, Formula shift) => Subtract(Card(points), Overlap(points, shift));
    private static Formula Deficit(Formula size, Formula shifts, Formula points) =>
        Subtract(Multiply(size, Card(points)), Call("CountTriples", shifts, points));
    private static Formula OnRow(Formula s, Formula m, Formula q, Formula f, Formula low) =>
        InSet(Tuple(s, m, q, f, low), V("ProfileRows"));
    private static Formula AtLevel(Formula fiber, long level) => Card(Call("Slice", fiber, N(level)));
    private static Formula Pattern(Formula m, Formula fiber) =>
        Call("PartialPattern", m, AtLevel(fiber, 0), AtLevel(fiber, 1), AtLevel(fiber, 2));
    private static Formula Mapped(Formula d, Formula e) => Call("MapLift", Call("Horizontal", d), e);

    private static Formula OtherFibers(Formula family, Formula w, Formula type)
    {
        Formula i = V("i"), fiber = Call(family, i);
        return All(i, type, If(Join(Neq, i, w),
            Or(Equal(fiber, Emptyset), Equal(fiber, V("Univ")))));
    }

    private static Formula Transfer(bool includeDirection = false)
    {
        Formula n = V("n"), ambient = Ambient(n), s = V("S"), b = V("B"), p = V("p");
        Formula u = V("u"), v = V("v"), w = V("w"), z = V("z");
        Formula k = Call("K", n, s, b, z);
        Formula span = Call("Span", Field, List(u, v, w));
        Formula closed = All(p, ambient, If(InSet(p, s), InSet(Seq(Minus, p), s)));
        Formula horizontal = All(p, ambient, If(InSet(p, s), InSet(p, span)));
        Formula cap = All(p, ambient, If(InSet(p, s), AtMost(Overlap(b, z), Overlap(b, p))));
        Formula premises = And(Parenthesized(closed), InSet(N(0), s), InSet(u, s), InSet(v, s), InSet(w, s),
            Call("LinearIndependent", Field, List(u, v, w)), Parenthesized(horizontal),
            NotMember(z, span), Parenthesized(cap), k);
        Formula statement = All(n, Nat, All(Join(Comma, s, b), Finset(ambient),
            All(Join(Comma, u, v, w, z), ambient, If(premises, V("False")))));
        Formula definition = All(n, Nat, All(Join(Comma, s, b), Finset(ambient),
            All(z, ambient, Join(Iff, k, TransferContinuation(ambient, s, b, z, includeDirection)))));
        return new Formula.Aligned([statement, definition]);
    }

    private static Formula TransferContinuation(Formula ambient, Formula s, Formula b, Formula z,
        bool includeDirection)
    {
        Formula wType = V("W"), e = V("e"), d = V("D"), i = V("i"), p = V("p");
        Formula fiber = Call("Fiber", e, b, i), cap = Loss(b, z);
        Formula a0 = AtLevel(fiber, 0), a1 = AtLevel(fiber, 1), a2 = AtLevel(fiber, 2);
        Formula localCap = All(i, wType, All(p, Cube,
            If(InSet(p, d), AtMost(Loss(fiber, Tuple(p, N(0))), cap))));
        Formula closed = All(p, Cube, If(InSet(p, d), InSet(Seq(Minus, p), d)));
        Formula residue = Equal(OverType(i, wType, Call("Residue", Add(a0, a1, a2))),
            Call("Residue", Card(b)));
        Formula spread = AtMost(OverType(i, wType, Call("Spread", a0, a1, a2)), cap);
        Formula score = Equal(OverType(i, wType, Deficit(Card(s), Call("Horizontal", d), fiber)),
            Deficit(Card(s), s, b));
        Formula[] coordinateConditions =
        [
            Equal(Mapped(d, e), s), Equal(Card(d), Card(s)), InSet(N(0), d),
            Parenthesized(closed), InSet(V("First"), d), InSet(V("Second"), d), InSet(V("Third"), d)
        ];
        Formula[] direction = includeDirection
            ? [Equal(Call(e, z), Tuple(Tuple(N(0), N(1)), N(0)))]
            : [];
        return All(wType, Subspaces(ambient), All(V("finiteW"), Call("Fintype", wType),
            All(e, Coordinates(ambient, wType), All(d, Finset(Cube),
                If(And([.. coordinateConditions, .. direction, Parenthesized(localCap), residue, spread, score]),
                    V("False"))))));
    }

    private static Formula UniquePartial()
    {
        Formula wType = V("W"), family = V("C"), w = V("w"), i = V("i");
        Formula a = V("a"), b = V("b"), c = V("c");
        Formula s = V("s"), m = V("m"), q = V("q"), f = V("f"), low = V("low");
        Formula Value(Formula fn) => Call("val", Call(fn, i));
        Formula Occupancy(Formula fn, long level) =>
            Parenthesized(All(i, wType, Equal(Value(fn), AtLevel(Call(family, i), level))));
        Formula spread = Equal(OverType(i, wType, Call("Spread", Value(a), Value(b), Value(c))), f);
        Formula allowed = All(i, wType, Equal(Call("AllowedOccupancy", s, Call("Residue", m), f,
            Call(a, i), Call(b, i), Call(c, i)), V("true")));
        Formula conclusion = SuchThat(w, wType, And(Equal(Card(Call(family, w)), m), Pattern(m, Call(family, w)),
            Parenthesized(OtherFibers(family, w, wType))));
        return All(wType, V("Type"), All(V("finiteW"), Call("Fintype", wType),
            All(family, Arrow(wType, Finset(CubeProduct)),
                All(Join(Comma, a, b, c), Arrow(wType, Call("Fin", N(28))),
                    All(Join(Comma, s, m, q, f, low), Nat,
                        If(And(OnRow(s, m, q, f, low), Occupancy(a, 0), Occupancy(b, 1), Occupancy(c, 2),
                                spread, Parenthesized(allowed)), conclusion))))));
    }

    private static Formula AmbientClose()
    {
        Formula n = V("n"), ambient = Ambient(n), a = V("A"), sSet = V("S"), b = V("B"), z = V("z");
        Formula wType = V("W"), e = V("e"), d = V("D"), family = V("C"), w = V("w");
        Formula s = V("s"), m = V("m"), q = V("q"), f = V("f"), low = V("low");
        Formula i = V("i"), p = V("p"), local = Call(family, w);
        Formula fibers = All(i, wType, Equal(Call(family, i), Call("Fiber", e, b, i)));
        Formula cap = All(p, ambient, If(InSet(p, a), AtMost(Add(Loss(b, p), N(1)), Call("min", m, N(9)))));
        Formula inside = All(p, ambient, If(InSet(p, sSet), AtMost(Overlap(b, z), Overlap(b, p))));
        Formula outside = All(p, ambient, If(NotMember(p, sSet), AtMost(Overlap(b, p), Overlap(b, z))));
        Formula assumptions = And(OnRow(s, m, q, f, low), Equal(Card(a), N(20)), Equal(Card(sSet), s),
            Join(Subseteq, sSet, a), InSet(N(0), sSet), Equal(Mapped(d, e), sSet),
            Parenthesized(fibers), Equal(Card(local), m), Pattern(m, local),
            Parenthesized(OtherFibers(family, w, wType)), Equal(q, Loss(b, z)),
            Parenthesized(cap), Parenthesized(inside), Parenthesized(outside),
            AtMost(low, Deficit(s, sSet, b)));
        Formula conclusion = AtMost(Call("DeficitTwenty", Call("Residue", m)), Deficit(N(20), a, b));
        Formula body = All(d, Finset(Cube), All(family, Arrow(wType, Finset(CubeProduct)), All(w, wType,
            All(Join(Comma, s, m, q, f, low), Nat, If(assumptions, conclusion)))));
        return All(n, Nat, All(Join(Comma, a, sSet, b), Finset(ambient), All(z, ambient,
            All(wType, Subspaces(ambient), All(V("finiteW"), Call("Fintype", wType),
                All(e, Coordinates(ambient, wType), body))))));
    }

    private static Formula NotMember(Formula item, Formula set) =>
        Seq(Neg, Sp, Parenthesized(InSet(item, set)));
    private static Formula Call(Formula name, params Formula[] args) => new Formula.Apply(name, [.. args]);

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
    private static Formula Add(params Formula[] terms) => Join(Plus, terms);
    private static Formula Subtract(Formula left, Formula right) =>
        Parenthesized(Join(Minus, left, right));
    private static Formula Multiply(Formula left, Formula right) => Join(Cdot, left, right);
    private static Formula InSet(Formula item, Formula set) => Join(InMacro, item, set);
    private static Formula Tuple(params Formula[] entries) => Parenthesized(Join(Comma, entries));
    private static Formula List(params Formula[] entries) => Seq(OpenBracket, Join(Comma, entries), CloseBracket);
    private static Formula Finset(Formula type) => Call("Finset", type);
    private static Formula Arrow(Formula domain, Formula codomain) => new Formula.TypeArrow(domain, codomain);
    private static Formula Nat => Seq(Mathbb, Grp(V("N")));
    private static Formula OverType(Formula i, Formula type, Formula term) =>
        Seq(new Formula.Subscript(Sum, Seq(i, Colon, Sp, type)), Sp, Parenthesized(term));
}
