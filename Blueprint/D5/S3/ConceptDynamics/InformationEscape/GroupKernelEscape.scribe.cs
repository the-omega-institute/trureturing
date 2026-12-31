using System.Linq;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.InformationEscape;

internal sealed class GroupKernelEscapeDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/ConceptDynamics/InformationEscape/GroupKernelEscape";
    private static Formula V(string s) => F.Id(s);
    private static Formula P(Formula x) => Seq(Open, x, Close);
    private static Formula Call(string name, params Formula[] xs) =>
        new Formula.Apply(V(name), [.. xs]);
    private static Formula All(string x, Formula t, Formula b) =>
        Seq(Forall, Sp, P(Seq(V(x), Colon, Sp, t)), Comma, Sp, b);
    private static Formula Instance(string tag, Formula t, Formula b) =>
        Seq(OpenBracket, Call(tag, t), CloseBracket, Comma, Sp, b);
    private static Formula Eqn(Formula x, Formula y) => Seq(x, F.Eq, y);
    private static Formula Le(Formula x, Formula y) =>
        new Formula.Relation(x, FormulaRelationOperator.LessThanOrEqual, y);
    private static Formula Mem(Formula x, Formula y) => Seq(x, Sp, InMacro, Sp, y);
    private static Formula If(Formula a, Formula b) =>
        new Formula.Logic(P(a), FormulaLogicOperator.Implies, P(b));
    private static Formula Or(Formula a, Formula b) =>
        new Formula.Logic(P(a), FormulaLogicOperator.Or, P(b));
    private static Formula Both(params Formula[] xs) => xs.Reverse().Aggregate((b, a) =>
        new Formula.Logic(P(a), FormulaLogicOperator.And, P(b)));
    private static Formula Equiv(Formula a, Formula b) => Seq(P(a), Sp, Iff, Sp, P(b));
    private static Formula Size(Formula x) => Call("card", x);
    private static Formula Sub(Formula x, Formula y) => P(Seq(x, Minus, y));
    private static Formula Mul(Formula x, Formula y) => Seq(x, Cdot, Sp, y);
    private static Formula Ty => Seq(V("Type"), Star);
    private static Formula G => V("G");
    private static Formula I => V("I");
    private static Formula J => V("J");
    private static Formula K => V("K");
    private static Formula A => V("A");
    private static Formula S => V("S");
    private static Formula T => V("T");
    private static Formula C => Call("cosetCatalog", K);
    private static Formula Hs(Formula s) => Call("jointSubgroup", K, s);
    private static Formula Full(Formula c) => Call("fullIndexSet", c);
    private static Formula Groups(Formula b, bool finite = true)
    {
        b = All("K", new Formula.TypeArrow(I, Call("Subgroup", G)), b);
        if (finite) b = Instance("Fintype", G, Instance("Fintype", I, b));
        return All("G", Ty, Instance("Group", G, All("I", Ty, b)));
    }
    private static Formula Logical(Formula b, bool finite = true)
    {
        b = All("f", new Formula.TypeArrow(J, Call("MonoidHom", G, A)), b);
        if (finite) b = Instance("Fintype", J, b);
        return Groups(All("J", Ty, All("A", Ty, Instance("MulOneClass", A, b))), finite);
    }
    private static Formula Intersection()
    {
        var at = If(Mem(V("i"), S), Mem(V("x"), Call("K", V("i"))));
        var test = Equiv(Mem(V("x"), Hs(S)), All("i", I, at));
        return Groups(All("S", Call("Finset", I), All("x", G, test)), false);
    }
    private static Formula Read()
    {
        var bundle = Call("primitives", Call("theoremAt", C, V("i")));
        var test = Equiv(Call("agrees", bundle, V("x"), V("y")),
            Mem(Mul(Call("inv", V("x")), V("y")), Call("K", V("i"))));
        return Groups(All("i", I, All("x", G, All("y", G, test))));
    }
    private static Formula Mix()
    {
        var k = Call("combined", K, V("f"));
        var left = Eqn(Call("apply", k, Call("inl", V("i"))), Call("K", V("i")));
        var right = Eqn(Call("apply", k, Call("inr", V("j"))), Call("ker", Call("f", V("j"))));
        return Logical(Both(All("i", I, left), All("j", J, right)), false);
    }
    private static Formula Counts(Formula c, Formula s, Formula h) => Both(
        Eqn(Call("escapeNumerator", c, s), Mul(Size(G), Sub(h, D(1)))),
        Eqn(Call("escapeRate", c, s), new Formula.Fraction(Sub(h, D(1)), Sub(Size(G), D(1)))));
    private static Formula Completion()
    {
        var z = V("z");
        var g = V("g");
        var k = V("k");
        var b = V("B");
        var survivors = Seq(OpenBrace, Mem(z, Call("escapePairs", C, S)), Sp, Mid, Sp,
            Call("agrees", b, Call("fst", z), Call("snd", z)), CloseBrace);
        var separate = If(Mem(k, Hs(S)), If(Call("agrees", b, g, Mul(g, k)), Eqn(k, D(1))));
        return All("B", Call("PrimitiveBundle", G),
            Equiv(Eqn(Size(survivors), D(0)), All("g", G, All("k", G, separate))));
    }
    private static Formula CosetLaw()
    {
        var i = V("i");
        var l = V("L");
        var e = Call("escapeNumerator", C, S);
        var missing = Hs(Call("without", C, i));
        var loss = Mul(Size(G), Sub(Size(missing), Size(Hs(Full(C)))));
        var essential = Seq(Neg, Sp, P(Le(missing, Call("K", i))));
        var blind = All("i", I, If(Mem(i, S), Le(l, Call("K", i))));
        var bound = Mul(Size(G), Sub(Size(l), D(1)));
        var sharp = Both(Le(bound, e), Equiv(Eqn(e, bound), Eqn(Hs(S), l)));
        return Groups(All("S", Call("Finset", I), Both(
            Counts(C, S, Size(Hs(S))), Equiv(Eqn(e, D(0)), Eqn(Hs(S), V("bottom"))),
            All("i", I, Eqn(Call("uniqueCaptureCount", C, i), loss)),
            Equiv(Call("CatalogIrredundant", C), All("i", I, essential)),
            Completion(), All("L", Call("Subgroup", G), If(blind, sharp)))));
    }
    private static Formula LogicalLaw()
    {
        var c = Call("cosetCatalog", Call("combined", K, V("f")));
        var s = Call("disjSum", Call("univ", I), T);
        var e = Call("escapeNumerator", c, s);
        var d = Call("natCard", A);
        var r = Size(J);
        var large = Seq(D(1), Lt, d);
        var h = new Formula.Power(d, Sub(r, Size(T)));
        var coordinates = Seq(LambdaLower, Sp, P(Seq(V("x"), Colon, Sp, Hs(Call("univ", I)))),
            Sp, Mapsto, Sp, LambdaLower, Sp, P(Seq(V("j"), Colon, Sp, J)), Sp, Mapsto, Sp,
            Call("apply", Call("f", V("j")), V("x")));
        var gain = Call("uniqueCaptureCount", c, Call("inr", V("j")));
        var law = Both(Counts(c, s, h),
            Equiv(Eqn(e, D(0)), Or(Eqn(T, Call("univ", J)), Eqn(d, D(1)))),
            Equiv(Seq(D(0), Lt, e), Both(Seq(T, Sp, Neq, Sp, Call("univ", J)), large)),
            Eqn(Call("escapeNumerator", c, Full(c)), D(0)),
            All("j", J, Eqn(gain, Mul(Size(G), Sub(d, D(1))))),
            Equiv(Call("CatalogIrredundant", c),
                Both(Call("CatalogIrredundant", C), Or(Eqn(r, D(0)), large))));
        return Logical(If(Call("Bijective", coordinates), All("T", Call("Finset", J), law)));
    }
    private static DocumentBlock Item(string name, string title, Formula statement,
        string prose, DescribeRole role = DescribeRole.Definition) =>
        Describe.Lean(DescribeId.Create("group-escape-" +
                name.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Module + "." + name), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How many distinct ordered pairs give the same readings?",
        H("Counting collisions by group differences"), Blocks(
            Paragraph(Text("A reading assigns a left coset to each state. "
                + "Two states collide when all selected readings agree. "
                + "The escape rate divides the number of ordered collisions between "
                + "distinct states by the number of ordered distinct pairs. "
                + "For a single state both counts vanish and the rational rate is zero.")),
            Item("jointSubgroup", "Differences invisible to every selected reading",
                Intersection(), "An empty selection leaves the entire group. "
                + "Adding a reading intersects the current subgroup with one more subgroup."),
            Item("cosetCatalog", "One coset reading per index", Read(),
                "The coset of x contains y exactly when the inverse of x times y belongs "
                + "to the subgroup. No normality is needed. For a homomorphism use its "
                + "kernel, since the image of this difference is the identity exactly "
                + "when the two images agree."),
            Item("group_hom_kernel_escape", "The common subgroup determines escape",
                CosetLaw(), "Choose the first state freely and multiply on the right by "
                + "a nonidentity element of the intersection. Each escaping pair occurs "
                + "once. A blind subgroup gives equality in the lower bound precisely "
                + "when it exhausts the intersection. An extra bundle of any index "
                + "universe must separate every such pair to complete the selection. "
                + "Removing one reading adds exactly the differences it alone detected. "
                + "For the six symmetries of a triangle, a reflection generates a "
                + "subgroup of order two, leaving six ordered pairs.",
                DescribeRole.Theorem),
            Item("combined", "Local and logical readings", Mix(),
                "The two index sets remain disjoint. Local readings keep their subgroups. "
                + "Each logical reading uses the kernel of its coordinate map."),
            Item("logical_subspace_completion", "Each omitted coordinate contributes a factor",
                LogicalLaw(), "Suppose the logical coordinates identify the common local "
                + "subgroup bijectively with all words. A surviving difference has identity "
                + "in every retained position. The omitted positions vary freely. "
                + "With at least one coordinate, surjectivity forces the alphabet to be "
                + "finite. With none, the empty word is unique. To preserve a local "
                + "distinction, multiply its difference by the inverse of a locally "
                + "invisible element with the same logical word. This cancels the logical "
                + "word without changing any local coset. For two binary logical coordinates "
                + "on four states, retaining zero, one and two coordinates leaves twelve, "
                + "four and zero ordered pairs respectively. This counts logical labels "
                + "in the code model and makes no assumption about a physical decoder.",
                DescribeRole.Theorem))));
}
