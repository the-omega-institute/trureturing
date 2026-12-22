using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.GroupWords;

internal sealed class NathansonProblem10Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/GroupWords/NathansonProblem10.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ArithUnits/nathanson2026sumintersections");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Nathanson Problem 10 is equivalent to an infinite binary multiplication fiber and finite inclusion-minimal supports at every length and target.",
        H("Binary fibers and inclusion-minimal supports"),
        Blocks(
            Node("ASD", "Asymptotically strict decrease", DecreaseFormula(),
                "Nathanson calls a sequence decreasing when each next set is contained in its predecessor and asymptotically strictly decreasing when infinitely many adjacent pairs are strict. The Lean sequence index j corresponds to the paper's positive index q = j + 1.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("spectrum", "The full positive spectrum", SpectrumFormula(),
                "The spectrum records the positive lengths for which the product of the common intersection equals the intersection of the products. Ordered factors and repetitions are retained. In Lean the exponent n is the zero-based representative of the paper's h = n + 1, so spectrum A = univ denotes every positive length and spectrumFamily S = {univ} denotes the singleton family of spectra.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("BinaryFiber", "The ambient binary fiber", BinaryFiberFormula(),
                "BinaryFiber x is the subtype of ordered pairs (a,b) with a*b = x. An infinite binary fiber pads on the left to give an infinite representation fiber at every positive length h >= 2, and conversely any eventual infinite representation fiber forces an infinite binary fiber.",
                DescribeRole.Definition, AssessedProvenance.FromRepo(Source)),
            Node("minimalSupports", "Finite inclusion-minimal supports", MinimalSupportsFormula(),
                "minimalSupports n x is the family of finite inclusion-minimal supports F for which x belongs to the exact (n+1)-fold product of F. Every such support has at most n+1 elements. Finiteness is exactly the condition that product membership commutes with intersections along asymptotically strictly decreasing families.",
                DescribeRole.Definition, AssessedProvenance.FromRepo(Source)),
            Describe.Lean(DescribeId.Create("nathanson-ten-result"), DeclarationHandle.Create(Prefix + "result"),
                H("Characterization of Problem 10"), StatementSource.FromAuthor(ResultFormula()),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Nathanson's v3 Problem 10 (v2 Problem 8) asks which semigroups satisfy both eventual infinite representation fibers and the condition that the family of spectra is a singleton. The source is Melvyn B. Nathanson, Problems and results on intersections of product sets and sumsets in semigroups, arXiv:2604.04781v3, p. 6. The issue for this resolution is #46391.")),
                    Paragraph(Text("The theorem translates the paper's positive length h to the Lean index n with h = n + 1. The paper's threshold h0 corresponds to n0 + 1, and its sequence index q corresponds to j + 1. Its left side is the conjunction of an n0 such that every n >= n0 has a target with infinitely many ordered (n+1)-factor representations, and spectrumFamily S = {univ}. Its right side is the conjunction of an x with an infinite BinaryFiber x and finite minimalSupports n x for every n and x.")),
                    Paragraph(Text("For the representation clause, repSet and Rep retain the complete ordered tuple and repetitions. The equivalence at binary length identifies Rep univ 1 x with BinaryFiber x. Splitting off the first factor gives the successor representation equivalence, so one infinite binary fiber pads to every length h >= 2. In the reverse direction, finiteness of every binary fiber would inductively make every representation fiber finite.")),
                    Paragraph(Text("For the spectrum clause, each representation has a finite support and the minimal-support lemma gives an inclusion-minimal finite support. Finite inclusion-minimal support families stabilize through an antitone intersection, so every positive length remains in the spectrum. If a family of inclusion-minimal supports is infinite, its uniformly bounded supports yield a sunflower with a common root and nonempty pairwise disjoint petals. The unions of successive tails of those supports are strictly decreasing, every tail still represents x at length n+1, and the common intersection is the root, whose (n+1)-fold product omits x by inclusion-minimality. This supplies the missing exponent.")),
                    Paragraph(Text("An infinite binary fiber also makes S infinite. A tail family of an injection from the naturals into S is strictly decreasing. With finite families of inclusion-minimal supports, every ASD sequence has spectrum univ. The strictly decreasing tail sequence supplies the reverse inclusion, giving spectrumFamily S = {univ}. The conclusion is for semigroups, with no identity or commutativity assumption.")),
                    Paragraph(Text("The Lean example uses the left-zero semigroup on the naturals, with a*b = a. Every positive product is its first factor. The binary fiber over 0 contains every pair (0,b), and the only inclusion-minimal support for a target x at any positive length is {x}."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("nathanson-2026-problem10-binary-fiber-minimum-supports"),
                    ResolutionKind.Proved))),
        []));

    private static Formula Named(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Call(string name, params Formula[] args) => Apply(Named(name), args);
    private static Formula Apply(Formula function, params Formula[] args) =>
        args.Length == 0 ? function : new Formula.Apply(function, [.. args]);
    private static Formula Qualified(string owner, string name, params Formula[] args) =>
        Apply(Seq(Named(owner), Dot, Named(name)), args);
    private static Formula Par(Formula value) => Seq(Open, value, Close);
    private static Formula All(string name, Formula type, Formula body) =>
        Seq(Forall, Sp, Par(Seq(F.Id(name), Sp, Colon, Sp, type)), Comma, Sp, body);
    private static Formula Ex(string name, Formula type, Formula body) =>
        Seq(Exists, Sp, Par(Seq(F.Id(name), Sp, Colon, Sp, type)), Comma, Sp, body);
    private static Formula Instance(string name, Formula type, Formula body) =>
        Seq(OpenBracket, Call(name, type), CloseBracket, Comma, Sp, body);
    private static Formula Fun(string name, Formula type, Formula body) =>
        Seq(Named("fun"), Sp, Par(Seq(F.Id(name), Sp, Colon, Sp, type)), Sp, Mapsto, Sp, body);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(Par(left), FormulaLogicOperator.And, Par(right));
    private static Formula Ne(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.NotEqual, right);
    private static Formula Nat() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Family(string type) => new Formula.TypeArrow(Nat(), Call("Set", F.Id(type)));
    private static Formula SetOf(string name, Formula type, Formula body) =>
        Seq(OpenBrace, F.Id(name), Sp, Colon, Sp, type, Sp, Mid, Sp, body, CloseBrace);
    private static Formula UnivSet() => Seq(OpenBrace, Named("univ"), CloseBrace);

    private static Formula DecreaseFormula()
    {
        var a = F.Id("A"); var j = F.Id("j");
        var next = Apply(a, new Formula.Binary(j, FormulaBinaryOperator.Add, D(1)));
        var current = Apply(a, j);
        var dec = All("j", Nat(), new Formula.Relation(next, FormulaRelationOperator.SubsetOf, current));
        var strict = Qualified("Set", "Infinite", SetOf("j", Nat(), Ne(current, next)));
        return Disp(All("S", Named("Type"), All("A", Family("S"),
            Eq(Call("ASD", a), Par(And(dec, strict))))));
    }

    private static Formula SpectrumFormula()
    {
        var a = F.Id("A"); var n = F.Id("n"); var aj = Apply(a, F.Id("j"));
        var body = Eq(Call("hfold", Par(Qualified("Set", "iInter", Fun("j", Nat(), aj))), n),
            Qualified("Set", "iInter", Fun("j", Nat(), Call("hfold", Apply(a, F.Id("j")), n))));
        return Disp(All("S", Named("Type"), Instance("Semigroup", F.Id("S"), All("A", Family("S"),
            Eq(Call("spectrum", a), SetOf("n", Nat(), body))))));
    }

    private static Formula BinaryFiberFormula()
    {
        var s = F.Id("S"); var x = F.Id("x"); var p = F.Id("p");
        var product = new Formula.Binary(Call("fst", p), FormulaBinaryOperator.Multiply, Call("snd", p));
        var fiber = SetOf("p", Seq(s, Times, Sp, s), Eq(product, x));
        return Disp(All("S", Named("Type"), Instance("Semigroup", s,
            All("x", s, Eq(Call("BinaryFiber", x), fiber)))));
    }

    private static Formula MinimalSupportsFormula()
    {
        var s = F.Id("S"); var n = F.Id("n"); var x = F.Id("x");
        var finset = Call("Finset", s);
        var represents = Fun("G", finset,
            new Formula.Relation(x, FormulaRelationOperator.MemberOf, Call("hfold", F.Id("G"), n)));
        var supports = SetOf("F", finset, Call("Minimal", Par(represents), F.Id("F")));
        return Disp(All("S", Named("Type"), Instance("Semigroup", s,
            All("n", Nat(), All("x", s, Eq(Call("minimalSupports", n, x), supports))))));
    }

    private static Formula ResultFormula()
    {
        var s = F.Id("S"); var n = F.Id("n"); var x = F.Id("x");
        var large = new Formula.Relation(F.Id("n0"), FormulaRelationOperator.LessThanOrEqual, n);
        var infiniteRep = Ex("x", s, Call("Infinite", Par(Call("Rep", Named("univ"), n, x))));
        var eventual = Ex("n0", Nat(), All("n", Nat(),
            new Formula.Logic(large, FormulaLogicOperator.Implies, infiniteRep)));
        var left = And(eventual, Eq(Call("spectrumFamily", s), UnivSet()));
        var right = And(Ex("x", s, Call("Infinite", Par(Call("BinaryFiber", x)))),
            All("n", Nat(), All("x", s, Qualified("Set", "Finite", Par(Call("minimalSupports", n, x))))));
        return Disp(All("S", Named("Type"), Instance("Semigroup", s,
            new Formula.Logic(left, FormulaLogicOperator.Iff, right))));
    }

    private static DocumentBlock Node(string name, string title, Formula formula, string prose,
        DescribeRole role, AssessedProvenance provenance) =>
        Describe.Lean(DescribeId.Create("nathanson-ten-" + name.ToLowerInvariant()), DeclarationHandle.Create(Prefix + name),
            H(title), StatementSource.FromAuthor(formula), provenance, Blocks(Paragraph(Text(prose))), role);
}
