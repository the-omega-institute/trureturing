using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.ArithmeticMaps;

internal sealed class PhunphayapNoppakaewPongsriiamPolygonsRefutationDocument
    : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/Combinatorics/Graph/ArithmeticMaps/PhunphayapNoppakaewPongsriiamPolygonsRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Digit/phunphayap2023digitsumarcs");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The arithmetic successor has cofinite range and has no directed polygons of any fixed length at least three.",
        H("Question 9 on arithmetic graph polygons has a negative answer in general"),
        Blocks(
            Definition("arithmeticGraph", "The arithmetic graph on positive integers",
                GraphFormula(), AssessedProvenance.FromLiterature(Source),
                "Page 2 of arXiv:2303.13017v1 defines a g-arc from positive x to positive y "
                    + "by the existence of a positive multiple m of x with g(m)=y. "
                    + "The domain of the arithmetic function is the positive naturals and its codomain is "
                    + "the nonnegative naturals, as in the page 2 range condition. "
                    + "Mathlib's Digraph represents the directed adjacency relation, including possible loops. "
                    + "PNat.dvd_iff identifies positive-natural divisibility with ordinary natural divisibility; "
                    + "the cast in the formula gives the underlying natural value."),
            Definition("cyclicNext", "Successor of a cyclic index",
                CyclicNextFormula(), AssessedProvenance.FromRepo(Source),
                "For i in Fin n the index i has natural value between zero and n-1. "
                    + "Its successor has value (i+1) modulo n, so the last index returns to zero. "
                    + "An input i provides the proof that n is positive."),
            Definition("ClosedTuple", "Closed directed tuples",
                ClosedTupleFormula(), AssessedProvenance.FromLiterature(Source),
                "Page 11 defines a triangle as a triple with edges from the first to the second, "
                    + "the second to the third, and the third to the first. For n at least three, "
                    + "the source defines an n-polygon by every consecutive directed edge and the last-to-first edge. "
                    + "The cyclic index formula expresses exactly these edges. "
                    + "The domain Fin n indexes ordered tuples, and repeated vertices are allowed by the printed definition."),
            Definition("polygons", "The set of all polygons of a fixed length",
                PolygonsFormula(), AssessedProvenance.FromLiterature(Source),
                "For a fixed arithmetic function g and natural length n, the set contains every "
                    + "ordered tuple of positive vertices satisfying ClosedTuple in arithmeticGraph g. "
                    + "The question only uses lengths n at least three, including triangles at length three."),
            Definition("claim", "The affirmative general reading of Question 9",
                Disp(Iff(Named("claim"), ClaimBody())), AssessedProvenance.FromRepo(Source),
                "Question 9, p. 11, asks: “Are there infinitely many triangles or n-polygons in G?” "
                    + "The introduction, p. 2, restricts g to arithmetic functions that are surjective "
                    + "or have range a cofinite subset of the nonnegative naturals. "
                    + "The complete affirmative claim quantifies over every such function, and every fixed n at least three, "
                    + "and requires the set of ordered polygons at that length to be infinite. "
                    + "The source's separate mention of triangles is the n=3 case."),
            Describe.Lean(
                DescribeId.Create("arithmetic-polygons-result"),
                DeclarationHandle.Create(Prefix + "result"),
                H("A cofinite-range arithmetic function without polygons"),
                StatementSource.FromAuthor(Disp(new Formula.Not(Par(ClaimBody())))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Take g(m)=m+1 on the positive naturals. Its range is exactly the naturals "
                        + "at least two, so the complement in the codomain is {0,1}, a finite set. "
                        + "For every g-arc x to y, a positive witness m has x dividing m, hence x ≤ m "
                        + "and y=m+1>x.")),
                    Paragraph(Text("Any nonempty finite tuple has a vertex of maximum natural value. "
                        + "The outgoing edge from that vertex to its cyclic successor would strictly increase "
                        + "the value, contradicting maximality. For this one function every set of polygons "
                        + "of length n≥3 is therefore empty. The affirmative claim would require the empty "
                        + "triangle set to be infinite. The Lean declaration is the literal negation of claim.")),
                    Paragraph(Text("The refutation uses the permitted cofinite-range branch. "
                        + "The surjective-only variant and the cases of the four individual functions "
                        + "s_b, τ, ω and Ω are separate questions."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("phunphayap-noppakaew-pongsriiam-2023-arithmetic-polygons"),
                    ResolutionKind.Refuted))),
        []));

    private static DocumentBlock Definition(string name, string title, Formula formula,
        AssessedProvenance provenance, string prose) =>
        Describe.Lean(DescribeId.Create("arithmetic-polygons-" + name.ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(formula), provenance,
            Blocks(Paragraph(Text(prose))), DescribeRole.Definition);

    private static Formula Named(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Apply(Formula function, params Formula[] arguments) =>
        arguments.Length == 0 ? function : new Formula.Apply(function, [.. arguments]);
    private static Formula Call(string name, params Formula[] arguments) =>
        Apply(Named(name), arguments);
    private static Formula Qualified(string owner, string name, params Formula[] arguments) =>
        Apply(Seq(Named(owner), Dot, Named(name)), arguments);
    private static Formula Par(Formula value) => Seq(Open, value, Close);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Some(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula Equal(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Iff(Formula left, Formula right) =>
        new Formula.Logic(Par(left), FormulaLogicOperator.Iff, Par(right));
    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(Par(left), FormulaLogicOperator.And, Par(right));
    private static Formula Or(Formula left, Formula right) =>
        new Formula.Logic(Par(left), FormulaLogicOperator.Or, Par(right));
    private static Formula Imp(Formula left, Formula right) =>
        new Formula.Logic(Par(left), FormulaLogicOperator.Implies, Par(right));
    private static Formula Nat() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula PNat() => new Formula.Power(Nat(), Plus);
    private static Formula FunctionType() => new Formula.TypeArrow(PNat(), Nat());
    private static Formula Fin(Formula n) => Call("Fin", n);
    private static Formula TupleType(Formula n, Formula vertices) =>
        new Formula.TypeArrow(Fin(n), vertices);
    private static Formula CastNat(Formula value) => Par(Seq(value, Sp, Colon, Sp, Nat()));
    private static Formula Adj(Formula graph, Formula x, Formula y) =>
        Qualified("Digraph", "Adj", graph, x, y);
    private static Formula SetOf(string name, Formula type, Formula body) =>
        Seq(OpenBrace, F.Id(name), Sp, Colon, Sp, type, Sp, Mid, Sp, body, CloseBrace);

    private static Formula GraphFormula()
    {
        var g = F.Id("g");
        var x = F.Id("x");
        var y = F.Id("y");
        var m = F.Id("m");
        var divides = new Formula.Relation(CastNat(x), FormulaRelationOperator.Divides, CastNat(m));
        var witness = Some("m", PNat(), And(divides, Equal(Apply(g, m), CastNat(y))));
        return Disp(All("g", FunctionType(), All("x", PNat(), All("y", PNat(),
            Iff(Adj(Call("arithmeticGraph", g), x, y), witness)))));
    }

    private static Formula CyclicNextFormula()
    {
        var n = F.Id("n");
        var i = F.Id("i");
        var nextVal = Qualified("Fin", "val", Call("cyclicNext", i));
        var val = Qualified("Fin", "val", i);
        var increment = new Formula.Binary(val, FormulaBinaryOperator.Add, D(1));
        return Disp(All("n", Nat(), All("i", Fin(n),
            Equal(nextVal, Qualified("Nat", "mod", increment, n)))));
    }

    private static Formula ClosedTupleFormula()
    {
        var vertices = F.Id("V");
        var graph = F.Id("G");
        var n = F.Id("n");
        var v = F.Id("v");
        var i = F.Id("i");
        var edges = All("i", Fin(n), Adj(graph, Apply(v, i), Apply(v, Call("cyclicNext", i))));
        return Disp(All("V", Seq(Named("Type"), Caret, Star),
            All("G", Call("Digraph", vertices), All("n", Nat(),
                All("v", TupleType(n, vertices), Iff(Call("ClosedTuple", graph, v), edges))))));
    }

    private static Formula PolygonsFormula()
    {
        var g = F.Id("g");
        var n = F.Id("n");
        var v = F.Id("v");
        var tuples = SetOf("v", TupleType(n, PNat()),
            Call("ClosedTuple", Call("arithmeticGraph", g), v));
        return Disp(All("g", FunctionType(), All("n", Nat(),
            Equal(Call("polygons", g, n), tuples))));
    }

    private static Formula ClaimBody()
    {
        var g = F.Id("g");
        var n = F.Id("n");
        var range = Qualified("Set", "range", g);
        var admissible = Or(Qualified("Function", "Surjective", g),
            Qualified("Set", "Finite", new Formula.Power(Par(range), F.Id("c"))));
        var infinite = Qualified("Set", "Infinite", Call("polygons", g, n));
        return All("g", FunctionType(), Imp(admissible, All("n", Nat(), Imp(Le(D(3), n), infinite))));
    }
}
