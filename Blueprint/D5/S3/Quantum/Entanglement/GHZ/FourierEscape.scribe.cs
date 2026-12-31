using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.GHZ;

internal sealed class FourierEscapeDocument : IScribeDocumentDefinition
{
    private static Formula V(string s) => F.Id(s);
    private static Formula P(Formula f) => Seq(Open, f, Close);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(V(name), [.. args]);
    private static Formula All(string x, Formula t, Formula body) =>
        Seq(Forall, Sp, P(Seq(V(x), Colon, Sp, t)), Comma, Sp, body);
    private static Formula Eqn(Formula x, Formula y) => Seq(x, F.Eq, y);
    private static Formula Le(Formula x, Formula y) =>
        new Formula.Relation(x, FormulaRelationOperator.LessThanOrEqual, y);
    private static Formula If(Formula a, Formula b) =>
        new Formula.Logic(P(a), FormulaLogicOperator.Implies, P(b));
    private static Formula Both(Formula a, Formula b) =>
        new Formula.Logic(P(a), FormulaLogicOperator.And, P(b));
    private static Formula Equiv(Formula a, Formula b) => Seq(P(a), Sp, Iff, Sp, P(b));
    private static Formula Mul(Formula x, Formula y) => Seq(x, Cdot, Sp, y);
    private static Formula Pred(Formula x) => P(Seq(x, Minus, D(1)));
    private static Formula Nat => Seq(Mathbb, Grp(V("N")));
    private static Formula M => V("m");
    private static Formula Q => V("d");
    private static Formula N => Seq(M, Plus, D(1));
    private static Formula Size => new Formula.Power(Q, N);
    private static Formula Pairs => Mul(Size, Pred(Q));
    private static Formula Rate => new Formula.Fraction(Pred(Q), Pred(Size));
    private static Formula Z => Call("ZMod", Q);
    private static Formula Sector => new Formula.TypeArrow(Call("Fin", M), Z);
    private static Formula Site => Call("Fin", N);
    private static Formula Word => new Formula.TypeArrow(Site, Z);
    private static Formula Lab => Call("Label", M, Q);
    private static Formula Dimensions(Formula f) => All("m", Nat, All("d", Nat, f));
    private static Formula Positive(Formula f) =>
        Dimensions(Seq(Forall, Sp, OpenBracket, Call("NeZero", Q), CloseBracket, Comma, Sp, f));
    private static Formula Range(Formula f) => Positive(If(Le(D(2), M), If(Le(D(2), Q), f)));
    private static Formula X => V("x");
    private static Formula Y => V("y");
    private static Formula C => V("C");
    private static Formula S => V("S");
    private static Formula I => V("i");
    private static Formula Two(Formula f) => All("x", Lab, All("y", Lab, f));
    private static Formula First(Formula x) => Call("fst", x);
    private static Formula Second(Formula x) => Call("snd", x);
    private static Formula Vector(Formula i) => Call("fourierVector", Second(X),
        Call("cons", D(0), First(X)), i);
    private static Formula SumOn(string name, Formula t, Formula f) =>
        Seq(new Formula.Subscript(Sum, Seq(V(name), Colon, Sp, t)), Sp, P(f));
    private static Formula Deletions()
    {
        Formula At(Formula w) => Vector(Call("update", w, V("k"), V("t")));
        var value = SumOn("t", Z, Mul(At(I), Call("star", At(V("j")))));
        return Positive(All("x", Lab, All("k", Site, All("i", Word, All("j", Word,
            Eqn(Call("deletions", X, V("k"), I, V("j")), value))))));
    }
    private static Formula Shift()
    {
        var translated = P(Seq(LambdaLower, Sp, V("k"), Colon, Site, Comma, Sp,
            Call("i", V("k")), Plus, D(1)));
        return Positive(All("x", Lab, Eqn(Call("shift", X),
            SumOn("i", Word, Mul(Call("star", Vector(I)), Vector(translated))))));
    }
    private static Formula Count(Formula c, Formula s) => Call("escapeNumerator", c, s);
    private static Formula Pair(Formula r, Formula a) => P(Seq(r, Comma, a));
    private static Formula Boundary()
    {
        var ind = Call("indistinguishable", C, S, X, Y);
        var local = Two(If(Eqn(Call("deletions", X), Call("deletions", Y)), ind));
        var tight = Eqn(Count(C, S), Pairs);
        var exact = Equiv(tight, Two(If(ind, Eqn(First(X), First(Y)))));
        var separates = All("r", Sector, All("a", Z, All("b", Z, If(
            Call("agrees", Call("primitives", Call("theoremAt", C, I)),
                Pair(V("r"), V("a")), Pair(V("r"), V("b"))), Eqn(V("a"), V("b"))))));
        var closure = If(tight, All("i", Call("Index", C), Equiv(
            Eqn(Count(C, Call("insert", I, S)), D(0)), separates)));
        var result = Both(Le(Pairs, Count(C, S)), Both(Seq(D(0), Lt, Rate),
            Both(Le(Rate, Call("escapeRate", C, S)), Both(exact, closure))));
        return Positive(If(Le(D(2), Q), All("C", Call("Catalog", Call("arena", M, Q)),
            All("S", Call("Finset", Call("Index", C)), If(local, result)))));
    }
    private static Formula Design => Call("experiment", M, Q);
    private static Formula Experiment()
    {
        Formula Kernel(string b, string readout) => Two(Equiv(
            Call("agrees", Call("primitives", Call("theoremAt", Design, V(b))), X, Y),
            Eqn(Call(readout, X), Call(readout, Y))));
        return Range(Both(Eqn(Call("Index", Design), V("Bool")),
            Both(Kernel("false", "deletions"), Kernel("true", "shift"))));
    }
    private static Formula Completion()
    {
        var left = Call("without", Design, V("true"));
        Formula Gain(string b) => Call("uniqueCaptureCount", Design, V(b));
        return Range(Both(Eqn(Count(Design, left), Pairs),
            Both(Eqn(Call("escapeRate", Design, left), Rate),
            Both(Eqn(Call("escapeRate", Design, Call("fullIndexSet", Design)), D(0)),
            Both(Eqn(Gain("true"), Pairs),
            Both(Eqn(Gain("false"), Mul(Size, Pred(new Formula.Power(Q, M)))),
                Call("CatalogIrredundant", Design)))))));
    }

    private static DocumentBlock Item(string name, string title, Formula statement,
        string prose, DescribeRole role = DescribeRole.Definition) =>
        Describe.Lean(DescribeId.Create("ghz-fourier-" + name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create("D5/S3/Quantum/Entanglement/GHZ/FourierEscape." + name),
            H(title), StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Deleting any site erases the Fourier frequency. With at least three sites, proper marginals determine the cyclic sector and a simultaneous shift recovers the frequency.",
        H("What survives deletion of a site?"), Blocks(
            Paragraph(Text("Take m plus one sites of local dimension d. A sector consists of the strings obtained by adding one common residue to every entry of a string starting at zero. The Fourier vectors on each sector have disjoint support from those on other sectors. Within a sector the d frequencies give orthogonal unit vectors by character orthogonality.")),
            Item("Label", "Sector and frequency",
                Dimensions(Eqn(Lab, Seq(P(Sector), Times, Sp, Z))),
                "The first component lists the offsets from the initial site. The second is the Fourier frequency."),
            Item("arena", "The finite basis",
                Positive(Eqn(Call("arena", M, Q), Call("ofFintype", Lab))),
                "Ordered pairs of different labels represent distinct orthogonal pure states for m and d at least two."),
            Item("deletions", "All one-site partial traces", Deletions(),
                "Updating the same site in both strings and summing over its common value traces it out. The ignored entries of the row and column indices merely repeat matrix entries. Every smaller marginal follows by further traces. Within one sector any two different strings differ at every site. Thus only diagonal terms survive and the character cancels against its conjugate."),
            Item("shift", "Joint cyclic correlation", Shift(),
                "The permutation translates every site of the input string by one. On a sector it advances the Fourier argument by the frequency. The expectation is therefore the standard additive character of that frequency. This is a complex unitary correlation. Its value distinguishes all frequencies even in composite dimension."),
            Item("marginal_boundary", "Sharp bound and exact separation criterion", Boundary(),
                "The bound holds for every number of sites, including one or two, in local dimension at least two. The locality hypothesis permits any processing of the full list of partial traces. Each label has d minus one other frequencies in the same sector. All these ordered pairs escape. Equality excludes exactly the collisions between different sectors. Once equality holds, a further entry removes every remaining pair precisely when its primitives separate each pair of frequencies within each fixed sector. Rates are rational and count ordered distinct pairs.",
                DescribeRole.Theorem),
            Item("experiment", "Two complementary entries", Experiment(),
                "Each entry has a single cut given by equality of the displayed readout. The first law identifies equal marginals with equal offsets. To recover one offset, delete a site different from both the initial site and the desired site. The surviving diagonal support fixes their difference. This requires at least three sites. With two sites each single-site marginal is the identity divided by d, independent of both offsets and frequency. The second law evaluates the shift as a character."),
            Item("shift_completion", "The cost of removing either entry", Completion(),
                "The marginal entry attains the lower bound. Adding the shift leaves no pair. Keeping only the shift fixes the frequency and permits every other sector, giving the second unique count. Both counts are positive, so each removal strictly increases the escape rate.",
                DescribeRole.Theorem))));
}
