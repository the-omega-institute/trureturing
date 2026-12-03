using System.Linq;
using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry;

internal sealed class JohnsonRaviTwentyLocalGeometryDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Directional loss in the unique partial fiber", H("Directional loss in the unique partial fiber"),
        Blocks(
            Claim("johnson-ravi-twenty-stays-in-unique-partial-fiber", "stays_in_unique_partial_fiber",
                "Small loss forces the shift to preserve the fiber", Stays(),
                "Fiber(B,w) consists of the first coordinates of the points of B with second coordinate w. " +
                "The empty set and Univ are the two extreme fibers. Loss is cardinality minus overlap under the shift. " +
                "A shift to either extreme would lose more than q in one of the two directions."),
            Claim("johnson-ravi-twenty-loss-eq-unique-partial-fiber", "loss_eq_unique_partial_fiber",
                "All loss is in the partial fiber", FiberLoss(),
                "A shift (d,0) preserves every second coordinate. Empty and full fibers each contribute zero."),
            Claim("johnson-ravi-twenty-sum-losses-eq", "sum_losses_eq",
                "Total directional loss is the triple-count deficit", SumLosses(),
                "Overlap counts points b of B with d+b in B. CountTriples sums this overlap over the shifts in A. " +
                "The difference is in the naturals."),
            Claim("johnson-ravi-twenty-loss-compl-general", "loss_compl_general",
                "Complementing preserves directional loss", ComplementLoss(),
                "The complement is in the full finite group. The two losses agree by counting a subset and its translate."),
            Claim("johnson-ravi-twenty-close-partial", "close_partial",
                "The unique partial fiber satisfies the twenty-shift bound", ClosePartial(),
                "The ternary field is F and Cube is its three-dimensional vector space. Slice(C,k) is the cube section at level k. " +
                "The row supplies the permitted occupancy, directional cap, spread and lower budget. " +
                "The proof uses the cardinality-square bound for sizes five and eight and directional matching bounds for the other sizes."))));

    private static DocumentBlock.Describe Claim(string id, string name, string title, Formula statement,
        string explanation, DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + name),
            H(title), StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), role);

    private static Formula CubeProduct => Join(Times, V("Cube"), V("F"));
    private static Formula Card(Formula set) => Call("card", set);
    private static Formula Fiber(Formula points, Formula index) => Call("Fiber", points, index);
    private static Formula Loss(Formula points, Formula shift) =>
        Subtract(Card(points), Call("Overlap", points, shift));
    private static Formula Deficit(Formula count, Formula shifts, Formula points) =>
        Subtract(Multiply(count, Card(points)), Call("CountTriples", shifts, points));
    private static Formula OtherFibers(Formula points, Formula w, Formula type)
    {
        Formula v = V("v"), fiber = Fiber(points, v);
        return All(v, type, If(Join(Neq, v, w),
            Or(Equal(fiber, Emptyset), Equal(fiber, V("Univ")))));
    }

    private static Formula ProductStatement(bool stays)
    {
        Formula p = V("P"), wType = V("W"), points = V("B"), w = V("w"), d = V("d"), q = V("q");
        Formula product = Join(Times, p, wType), partialSize = Card(Fiber(points, w));
        Formula others = Parenthesized(OtherFibers(points, w, wType));
        Formula hypotheses = And(others, AtMost(Loss(points, d), q), Less(q, partialSize),
            Less(Add(q, partialSize), Call("card", p)));
        Formula statement = stays
            ? All(d, product, All(q, Nat, If(hypotheses, Equal(Call("snd", d), N(0)))))
            : All(d, p, If(others, Equal(Loss(points, Tuple(d, N(0))), Loss(Fiber(points, w), d))));
        Formula data = All(points, Finset(product), All(w, wType, statement));
        if (!stays)
            data = All(V("finiteW"), Call("Fintype", wType), data);
        Formula withInstances = All(V("groupP"), Call("AddCommGroup", p),
            All(V("finiteP"), Call("Fintype", p), All(V("decEqP"), Call("DecidableEq", p),
                All(V("groupW"), Call("AddCommGroup", wType),
                    All(V("decEqW"), Call("DecidableEq", wType), data)))));
        return All(p, V("Type"), All(wType, V("Type"), withInstances));
    }

    private static Formula Stays() => ProductStatement(stays: true);
    private static Formula FiberLoss() => ProductStatement(stays: false);

    private static Formula SumLosses()
    {
        Formula g = V("G"), a = V("A"), b = V("B"), d = V("d");
        return All(g, V("Type"), All(V("add"), Call("Add", g), All(V("decEq"), Call("DecidableEq", g),
            All(Join(Comma, a, b), Finset(g),
                Equal(Prescribed(d, a, Loss(b, d)), Deficit(Card(a), a, b))))));
    }

    private static Formula ComplementLoss()
    {
        Formula g = V("G"), b = V("B"), d = V("d");
        return All(g, V("Type"), All(V("group"), Call("AddCommGroup", g),
            All(V("finite"), Call("Fintype", g), All(V("decEq"), Call("DecidableEq", g),
                All(b, Finset(g), All(d, g, Equal(Loss(Call("Complement", b), d), Loss(b, d))))))));
    }

    private static Formula ClosePartial()
    {
        Formula a = V("A"), sSet = V("S"), c = V("C"), d = V("d");
        Formula s = V("s"), m = V("m"), q = V("q"), f = V("f"), low = V("low");
        Formula Slices(long level) => Card(Call("Slice", c, N(level)));
        Formula onPlane = All(d, CubeProduct, If(InSet(d, sSet), Equal(Call("snd", d), N(0))));
        Formula inside = All(d, CubeProduct, If(InSet(d, sSet), AtMost(Loss(c, d), q)));
        Formula outside = All(d, CubeProduct, If(InSet(d, Join(Setminus, a, sSet)), AtMost(q, Loss(c, d))));
        return All(Join(Comma, a, sSet, c), Finset(CubeProduct), All(Join(Comma, s, m, q, f, low), Nat,
            If(And(InSet(Tuple(s, m, q, f, low), V("ProfileRows")),
                    Equal(Card(a), N(20)), Equal(Card(sSet), s), Join(Subseteq, sSet, a), InSet(N(0), sSet),
                    Parenthesized(onPlane), Equal(Card(c), m),
                    Call("PartialPattern", m, Slices(0), Slices(1), Slices(2)),
                    Parenthesized(inside), Parenthesized(outside), AtMost(low, Deficit(s, sSet, c))),
                AtMost(Call("DeficitTwenty", Call("Residue", m)), Deficit(N(20), a, c)))));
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
    private static Formula InSet(Formula item, Formula set) => Join(InMacro, item, set);
    private static Formula Tuple(params Formula[] entries) => Parenthesized(Join(Comma, entries));
    private static Formula Finset(Formula type) => Call("Finset", type);
    private static Formula Nat => Seq(Mathbb, Grp(V("N")));
    private static Formula Prescribed(Formula i, Formula indices, Formula term) =>
        Seq(new Formula.Subscript(Sum, InSet(i, indices)), Sp, Parenthesized(term));
}
