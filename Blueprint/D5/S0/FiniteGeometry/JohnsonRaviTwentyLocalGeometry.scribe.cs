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
            Claim("johnson-ravi-twenty-across-le-loss", "across_le_loss",
                "The drop in fiber occupancy is bounded by directional loss", AcrossLoss(),
                "Fiber(B,w) consists of the first coordinates of the points of B with second coordinate w. " +
                "Loss is cardinality minus overlap under the shift, with subtraction in the naturals. " +
                "Points of the starting fiber that survive the shift inject into the target fiber. " +
                "Each remaining point contributes to the directional loss in B."),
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
                "The proof uses the cardinality-square bound for sizes five and eight and directional matching bounds for the other sizes."),
            Claim("johnson-ravi-twenty-translate", "translate",
                "Cube translation", TranslationDefinition(),
                "The image of X under addition of u.", DescribeRole.Definition),
            Claim("johnson-ravi-twenty-mem-translate", "mem_translate",
                "Membership in a translated set", TranslationMembership(),
                "Translation by u is a bijection with inverse translation by minus u."),
            Claim("johnson-ravi-twenty-translate-add", "translate_add",
                "Composing translations", TranslationComposition(),
                "Composition adds the two translation vectors."),
            Claim("johnson-ravi-twenty-cross", "cross",
                "Overlap between successive slices", CrossDefinition(),
                "Count points in slice z whose translate lies in slice 1+z.", DescribeRole.Definition),
            Claim("johnson-ravi-twenty-cross-le", "cross_le",
                "Cross overlap bound", CrossBound(),
                "A matched point belongs to both slices after translation."),
            Claim("johnson-ravi-twenty-cross-eq-sum", "cross_eq_sum",
                "Transverse overlap decomposition", CrossSum(),
                "Every point has one second coordinate."),
            Claim("johnson-ravi-twenty-full-cross-forces-translation", "full_cross_forces_translation",
                "Saturated cross forces a translate", FullCross(),
                "Equal slice sizes and saturation force equality after translation."),
            Claim("johnson-ravi-twenty-saturated-transverse-count", "saturated_transverse_count",
                "Divisibility of saturated alignment count", SaturatedCount(),
                "The number of matching translations is bounded by the order of the stabilizer of the nonempty slice."),
            Claim("johnson-ravi-twenty-count-high-overlap", "count_high_overlap",
                "Bound on shifts with high overlap", HighCount(),
                "The horizontal mass bounds the horizontal count. The two other signs contribute equally."),
            Claim("johnson-ravi-twenty-score-bound-at-threshold", "score_bound_at_threshold",
                "Score bound at an overlap threshold", ThresholdScore(),
                "Every overlap below k is at most k-1."),
            Claim("johnson-ravi-twenty-tail-score-le", "tail_score_le",
                "Tail score bound", TailScore(),
                "Separate the horizontal mass and the two signs of transverse high overlap."),
            Claim("johnson-ravi-twenty-shape-geometry", "shape_geometry",
                "Geometry of the twenty-shift partial patterns", ShapeGeometry(),
                "The three occupancies determine the horizontal mass and the sum of adjacent minima."),
            Claim("johnson-ravi-twenty-horizontal-score-le", "horizontal_score_le",
                "Horizontal score bound", HorizontalScore(),
                "Only pairs in the same slice contribute to horizontal shifts."),
            Claim("johnson-ravi-twenty-saturated-prefix", "saturated_prefix",
                "Saturation of the nonzero prefix losses", PrefixSaturation(),
                "The zero shift contributes zero loss. The total budget forces the other losses to attain the cap."))));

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

    private static Formula AcrossLoss()
    {
        Formula p = V("P"), wType = V("W"), b = V("B"), d = V("d"), w = V("w");
        Formula product = Join(Times, p, wType);
        Formula drop = Subtract(Card(Fiber(b, w)), Card(Fiber(b, Add(Call("snd", d), w))));
        Formula data = All(b, Finset(product), All(d, product, All(w, wType, AtMost(drop, Loss(b, d)))));
        return All(p, V("Type"), All(wType, V("Type"),
            All(V("groupP"), Call("AddCommGroup", p), All(V("finiteP"), Call("Fintype", p),
                All(V("decEqP"), Call("DecidableEq", p), All(V("groupW"), Call("AddCommGroup", wType),
                    All(V("decEqW"), Call("DecidableEq", wType), data)))))));
    }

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

    private static Formula Translation(Formula u, Formula x) => Call("Translate", u, x);
    private static Formula Slice(Formula c, Formula z) => Call("Slice", c, z);
    private static Formula SliceSize(Formula c, Formula z) => Card(Slice(c, z));
    private static Formula Cross(Formula c, Formula u, Formula z) => Call("Cross", c, u, z);
    private static Formula SumField(Formula w, Formula term) =>
        Seq(new Formula.Subscript(Sum, Join(InMacro, w, V("F"))), Sp, Parenthesized(term));
    private static Formula CrossMass(Formula c) => SumField(V("w"),
        Call("min", SliceSize(c, V("w")), SliceSize(c, Add(N(1), V("w")))));
    private static Formula HorizontalMass(Formula c) =>
        Add(new Formula.Power(SliceSize(c, N(0)), N(2)),
            new Formula.Power(SliceSize(c, N(1)), N(2)),
            new Formula.Power(SliceSize(c, N(2)), N(2)));
    private static Formula Overlap(Formula c, Formula d) => Call("Overlap", c, d);
    private static Formula Filter(Formula x, Formula domain, Formula condition) =>
        Seq(OpenBrace, x, Sp, InMacro, Sp, domain, Sp, Mid, Sp, condition, CloseBrace);

    private static Formula TranslationDefinition()
    {
        Formula u = V("u"), x = V("x"), X = V("X");
        return All(u, V("Cube"), All(X, Finset(V("Cube")),
            Equal(Translation(u, X), Filter(x, V("Cube"), InSet(Subtract(x, u), X)))));
    }

    private static Formula TranslationMembership()
    {
        Formula u = V("u"), x = V("x"), X = V("X");
        return All(Join(Comma, u, x), V("Cube"), All(X, Finset(V("Cube")),
            Join(Iff, InSet(x, Translation(u, X)), InSet(Subtract(x, u), X))));
    }

    private static Formula TranslationComposition()
    {
        Formula u = V("u"), v = V("v"), X = V("X");
        return All(Join(Comma, u, v), V("Cube"), All(X, Finset(V("Cube")),
            Equal(Translation(Add(u, v), X), Translation(u, Translation(v, X)))));
    }

    private static Formula CrossDefinition()
    {
        Formula c = V("C"), u = V("u"), z = V("z"), x = V("x");
        return All(c, Finset(CubeProduct), All(u, V("Cube"), All(z, V("F"),
            Equal(Cross(c, u, z), Card(Filter(x, Slice(c, z), InSet(Add(u, x), Slice(c, Add(N(1), z)))))))));
    }

    private static Formula CrossBound()
    {
        Formula c = V("C"), u = V("u"), z = V("z");
        return All(c, Finset(CubeProduct), All(u, V("Cube"), All(z, V("F"),
            AtMost(Cross(c, u, z), Call("min", SliceSize(c, z), SliceSize(c, Add(N(1), z)))))));
    }

    private static Formula CrossSum()
    {
        Formula c = V("C"), u = V("u"), z = V("z");
        return All(c, Finset(CubeProduct), All(u, V("Cube"),
            Equal(Overlap(c, Tuple(u, N(1))), SumField(z, Cross(c, u, z)))));
    }

    private static Formula FullCross()
    {
        Formula c = V("C"), u = V("u"), z = V("z");
        return All(c, Finset(CubeProduct), All(u, V("Cube"), All(z, V("F"),
            If(And(Equal(SliceSize(c, z), SliceSize(c, Add(N(1), z))),
                AtMost(CrossMass(c), Overlap(c, Tuple(u, N(1))))),
                Equal(Translation(u, Slice(c, z)), Slice(c, Add(N(1), z)))))));
    }

    private static Formula SaturatedCount()
    {
        Formula c = V("C"), z = V("z"), u = V("u"), k = V("k");
        Formula saturated = Card(Filter(u, V("Cube"), AtMost(CrossMass(c), Overlap(c, Tuple(u, N(1))))));
        return All(c, Finset(CubeProduct), All(z, V("F"),
            If(And(Call("Nonempty", Slice(c, z)), Equal(SliceSize(c, z), SliceSize(c, Add(N(1), z)))),
                Seq(Exists, Sp, k, Colon, Sp, Nat, Comma, Sp,
                    And(AtMost(saturated, k), Parenthesized(Or(Equal(k, N(0)),
                        Parenthesized(And(Call("Divides", k, N(27)), AtMost(k, SliceSize(c, z)))))))))));
    }

    private static Formula PositiveHigh(Formula c, Formula k) =>
        Card(Filter(V("u"), V("Cube"), AtMost(k, Overlap(c, Tuple(V("u"), N(1))))));

    private static Formula HighCount()
    {
        Formula c = V("C"), k = V("k"), h = V("h"), t = V("t"), d = V("d");
        return All(c, Finset(CubeProduct), All(Join(Comma, k, h, t), Nat,
            If(And(Less(Subtract(HorizontalMass(c), Card(c)), Multiply(k, Parenthesized(Add(h, N(1))))),
                AtMost(PositiveHigh(c, k), t)),
                AtMost(Card(Filter(d, Parenthesized(CubeProduct),
                    And(Join(Neq, d, N(0)), AtMost(k, Overlap(c, d))))), Add(h, Multiply(N(2), t))))));
    }

    private static Formula ThresholdScore()
    {
        Formula c = V("C"), r = V("R"), k = V("k"), d = V("d");
        return All(Join(Comma, c, r), Finset(CubeProduct), All(k, Nat,
            If(And(Less(N(0), k), Parenthesized(All(d, CubeProduct, If(InSet(d, r), AtMost(Overlap(c, d), k))))),
                AtMost(Prescribed(d, r, Overlap(c, d)),
                    Add(Multiply(Subtract(k, N(1)), Card(r)), Card(Filter(d, r, AtMost(k, Overlap(c, d)))))))));
    }

    private static Formula TailScore()
    {
        Formula s = V("S"), a = V("A"), c = V("C"), k = V("k"), m = V("m"), t = V("t"), d = V("d");
        Formula tail = Parenthesized(Join(Setminus, a, s));
        Formula prefix = Call("CountTriples", s, c);
        return All(Join(Comma, s, a, c), Finset(CubeProduct), All(Join(Comma, k, m, t), Nat,
            If(And(Less(N(0), k), Join(Subseteq, s, a),
                Parenthesized(All(d, CubeProduct, If(InSet(d, s), Equal(Call("snd", d), N(0))))),
                AtMost(HorizontalMass(c), Add(prefix, m)), AtMost(PositiveHigh(c, k), t),
                Parenthesized(All(d, CubeProduct, If(InSet(d, tail), AtMost(Overlap(c, d), k))))),
                AtMost(Call("CountTriples", a, c),
                    Add(prefix, m, Multiply(Subtract(k, N(1)), Card(tail)), Multiply(N(2), t))))));
    }

    private static Formula ShapeGeometry()
    {
        Formula c = V("C"), m = V("m"), z = V("z");
        Formula Case(long size, long sliceBound, long crossMass, long horizontal) =>
            Parenthesized(And(Equal(m, N(size)), AtMost(SliceSize(c, z), N(sliceBound)),
                Equal(CrossMass(c), N(crossMass)), Equal(HorizontalMass(c), N(horizontal))));
        return All(c, Finset(CubeProduct), All(m, Nat,
            If(And(Equal(Card(c), m), Call("PartialPattern", m, SliceSize(c, N(0)), SliceSize(c, N(1)), SliceSize(c, N(2))),
                Join(Neq, m, N(5)), Join(Neq, m, N(8))),
                Seq(Exists, Sp, z, Colon, Sp, V("F"), Comma, Sp,
                    And(Equal(SliceSize(c, z), SliceSize(c, Add(N(1), z))), Less(N(0), SliceSize(c, z)),
                        Parenthesized(Or(Case(12, 6, 6, 72), Case(11, 2, 3, 83), Case(13, 2, 6, 89))))))));
    }

    private static Formula HorizontalScore()
    {
        Formula s = V("S"), c = V("C"), d = V("d");
        return All(Join(Comma, s, c), Finset(CubeProduct),
            If(Parenthesized(All(d, CubeProduct, If(InSet(d, s), Equal(Call("snd", d), N(0))))),
                AtMost(Call("CountTriples", s, c), HorizontalMass(c))));
    }

    private static Formula PrefixSaturation()
    {
        Formula s = V("S"), c = V("C"), q = V("q"), d = V("d");
        return All(Join(Comma, s, c), Finset(CubeProduct), All(q, Nat,
            If(And(InSet(N(0), s), Parenthesized(All(d, CubeProduct, If(InSet(d, s), AtMost(Loss(c, d), q)))),
                AtMost(Multiply(Subtract(Card(s), N(1)), q), Deficit(Card(s), s, c))),
                All(d, CubeProduct, If(And(InSet(d, s), Join(Neq, d, N(0))), AtMost(q, Loss(c, d)))))));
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
