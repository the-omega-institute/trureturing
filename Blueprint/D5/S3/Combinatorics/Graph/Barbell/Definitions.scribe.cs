using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Barbell;

internal sealed class DefinitionsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Barbell/Definitions.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/alsinai2026detour");
    private static readonly Formula Nat = Seq(Mathbb, Grp(F.Id("N")));
    private static readonly Formula Integers = Seq(Mathbb, Grp(F.Id("Z")));
    private static readonly Formula d = F.Id("d"), L = F.Id("L");
    private static readonly Formula x = F.Id("x"), y = F.Id("y"), w = F.Id("w");
    private static readonly Formula s = F.Id("S"), t = F.Id("T"), r = F.Id("r");
    private static readonly Formula p = F.Id("p"), k = F.Id("k");
    private static readonly Formula l = F.Id("l"), b = F.Id("b");
    private static readonly Formula a = F.Id("a"), q = F.Id("q"), h = F.Id("h"), i = F.Id("i");
    private static readonly Formula Vertex = Call("Vertex", d, L);
    private static readonly Formula Vertices = Call("Finset", Vertex);
    private static readonly Formula IntSets = Call("Finset", Integers);
    private static readonly Formula NatSets = Call("Finset", Nat);
    private static readonly Formula Bool = F.Id("Bool");
    private static readonly Formula Graph = Call("barbell", d, L);
    private static readonly Formula Orders = Call("maximalOrders", d, L);
    private static readonly Formula Labels = Call("labels", d, L);
    private static readonly Formula Candidates = Call("candidates", d, L);
    private static readonly Formula Maximal = Call("maximalCandidates", d, L);
    private static readonly Formula CandidateOrders = Call("candidateOrders", d, L);
    private static readonly Formula NegativeD = Seq(Minus, d);
    private static readonly Formula RightLabel = Seq(L, Plus, d);
    private static readonly Formula Bridge = Call("Icc", D(0), L);
    private static readonly Formula LeftX = Call("onLeft", x), LeftY = Call("onLeft", y);
    private static readonly Formula RightX = Call("onRight", x), RightY = Call("onRight", y);
    private static readonly Formula PX = Call("position", x), PY = Call("position", y);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The least order of an inclusion-maximal detour different-distance set in a barbell.",
        H("Equal-Clique Barbells and Their Arithmetic Candidate Sets"),
        Blocks(
            Paragraph(DefinitionDsl.Text(
                "Problem 4.3 (page 13) asks “Determine ddD for lollipops, barbells and tadpoles, "
                + "and both numbers for grids, sunlets, snakes and generalized Petersen graphs.” "
                + "Here the D in ddD is a subscript. For the barbells of Theorem 2.8 (page 6), "
                + "write d for m−1 and L for n+1. Each clique has d+1 vertices and the bridge "
                + "has L edges, including the case of no interior vertex.")),
            Node("vertex", "Vertex labels", "Vertex",
                Parameters(Equal(Vertex, Call("Sum", Call("Fin", d),
                    Call("Sum", Call("Fin", Seq(L, Plus, D(1))), Call("Fin", d))))),
                "The three summands are the left nonattachment vertices, the bridge from 0 through L, "
                + "and the right nonattachment vertices.", DescribeRole.Definition),
            Node("graph", "Barbell adjacency", "barbell", Endpoints(Adjacency()),
                "Within either clique every pair of distinct vertices is adjacent. The attachments "
                + "are bridge vertices 0 and L. On the bridge only consecutive indices are adjacent.",
                DescribeRole.Definition),
            Node("path-lengths", "Native simple-walk lengths", "pathLengths",
                Endpoints(Equal(Call("pathLengths", x, y), SetOf(r, Nat, Bind(Exists, p,
                    Call("Walk", Graph, x, y), And(Call("IsPath", p), Equal(Call("length", p), r)))))),
                "The support of a native simple walk has no repeated vertices. Length counts edges.",
                DescribeRole.Definition),
            Node("detour-distance", "Detour distance", "detourDistance",
                Endpoints(Equal(Call("detourDistance", x, y), Call("sSup", Call("pathLengths", x, y)))),
                "The nil walk gives zero on the diagonal. The maximum is attained at all endpoints.",
                DescribeRole.Definition),
            Node("ddd-set", "Detour different-distance sets", "IsDDD", Ddd(),
                "Definition 1.1 requires a nonempty proper set for which every outside vertex "
                + "distinguishes every two distinct selected vertices.", DescribeRole.Definition),
            Node("maximal-orders", "Orders of maximal sets", "maximalOrders", MaximalOrders(),
                "Maximality quantifies over all detour different-distance supersets.",
                DescribeRole.Definition),
            Node("position", "Clamped bridge coordinate", "position",
                Parameters(All(x, Vertex, Equal(PX, Call("ite", LeftX, D(0),
                    Call("ite", RightX, L, Call("bridgeIndex", x)))))),
                "On a bridge vertex bridgeIndex is the natural index of that vertex.",
                DescribeRole.Definition),
            Node("left-side", "Left nonattachment test", "onLeft",
                Parameters(All(x, Vertex, EquivTo(LeftX, Call("isInl", x)))),
                "The test is true exactly in the first summand.", DescribeRole.Definition),
            Node("right-side", "Right nonattachment test", "onRight",
                Parameters(All(x, Vertex, EquivTo(RightX, Call("isRightmostSummand", x)))),
                "The test is true exactly in the rightmost summand.", DescribeRole.Definition),
            Node("distance-formula", "Detour formula", "detourFormula", Endpoints(DistanceFormula()),
                "For distinct endpoints the length is d within one nonattachment class, d+i from the "
                + "left class to bridge index i, d+L−i from the right class to i, 2d+L between "
                + "classes, and the absolute index difference within the bridge. A simple walk "
                + "cannot cross a bridge cut twice. An end clique can contribute nonattachment "
                + "vertices only if an endpoint lies there. The longest walks join clique walks "
                + "that visit all clique vertices to the consecutive bridge subwalk.",
                DescribeRole.Definition),
            Node("bridge-point-sets", "Bridge subset generator", "bridgePointSets", BridgePointSets(),
                "Consecutive selected indices have odd gaps because an even gap forces an intervening "
                + "midpoint. The midpoint of the outer vertices of a consecutive triple is its "
                + "middle vertex, so consecutive gaps are equal.", DescribeRole.Definition),
            Node("side-labels", "Adjoining side labels", "withSides",
                Parameters(All(t, NatSets, All(l, Bool, All(b, Bool, Equal(
                    Call("withSides", d, L, t, l, b),
                    Union(Union(Call("intImage", t), Call("ite", l, Singleton(NegativeD), Emptyset)),
                        Call("ite", b, Singleton(RightLabel), Emptyset))))))),
                "The map intImage regards each natural index as an integer.",
                DescribeRole.Definition),
            Node("label-universe", "Allowed integer labels", "labels",
                Parameters(Equal(Labels, Union(Union(Singleton(NegativeD), Singleton(RightLabel)), Bridge))),
                "A side label represents a selected nonattachment vertex of its clique.",
                DescribeRole.Definition),
            Node("admissibility", "Arithmetic admissibility", "admissible", Admissibility(),
                "The two endpoint exclusions come from an outside vertex in each end clique. "
                + "A bridge vertex sees the absolute difference from an integer label, so a collision "
                + "between distinct labels forces their midpoint into the selected set.",
                DescribeRole.Definition),
            Node("admissibility-decision", "Decidable admissibility", "admissibleDecidable",
                Parameters(All(s, IntSets, Call("Decidable", Call("admissible", d, L, s)))),
                "The midpoint test ranges over finitely many pairs of labels and bridge indices.",
                DescribeRole.Definition),
            Node("candidates", "Admissible candidates", "candidates", CandidateFamily(),
                "The generator has all empty or singleton bridge choices and all odd-step progressions "
                + "within the bridge, combined with independent choices for the two side labels.",
                DescribeRole.Definition),
            Node("maximal-candidates", "Maximal candidates", "maximalCandidates",
                Parameters(All(s, IntSets, EquivTo(Member(s, Maximal), And(Member(s, Candidates),
                    Parenthesized(All(t, IntSets,
                        When(And(Member(t, Candidates), SubsetOf(s, t)), Equal(s, t)))))))),
                "Every arithmetic extension lifts to a graph extension using the existing representatives "
                + "on selected sides. In the reverse direction, injectivity on a detour different-distance "
                + "set makes every strict graph extension a strict arithmetic extension.",
                DescribeRole.Definition),
            Node("candidate-orders", "Orders of maximal candidates", "candidateOrders",
                Parameters(Equal(CandidateOrders, Call("image", F.Id("card"), Maximal))),
                "Each admissible graph set has at most one vertex per side and therefore has the same "
                + "cardinality as its image.", DescribeRole.Definition),
            Node("arithmetic-minimum", "Arithmetic minimum", "arithmeticNumber",
                Parameters(Equal(Call("arithmeticNumber", d, L), Call("ite",
                    Unequal(CandidateOrders, Emptyset), Call("min", CandidateOrders), D(0)))),
                "The bridge interval alone is an inclusion-maximal candidate for d at least two.",
                DescribeRole.Definition),
            Node("label", "Vertex compression", "label",
                Parameters(All(x, Vertex, Equal(Call("label", x), Call("ite", LeftX, NegativeD,
                    Call("ite", RightX, RightLabel, PX))))),
                "The middle case in the vertex sum uses the bridge position with its integer coercion.",
                DescribeRole.Definition))));

    private static DocumentBlock Node(string id, string title, string name, Formula formula,
        string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(DefinitionDsl.Text(prose))), role);

    private static Formula Adjacency()
    {
        var leftClique = And(Parenthesized(Or(LeftX, Equal(PX, D(0)))),
            Parenthesized(Or(LeftY, Equal(PY, D(0)))),
            Negate(RightX), Negate(RightY));
        var rightClique = And(Parenthesized(Or(RightX, Equal(PX, L))),
            Parenthesized(Or(RightY, Equal(PY, L))),
            Negate(LeftX), Negate(LeftY));
        var bridge = And(Negate(LeftX), Negate(LeftY), Negate(RightX), Negate(RightY),
            Parenthesized(Or(Equal(Seq(PX, Plus, D(1)), PY), Equal(Seq(PY, Plus, D(1)), PX))));
        var cases = Or(Or(leftClique, rightClique), bridge);
        return EquivTo(Call("Adj", Graph, x, y), And(Unequal(x, y), Parenthesized(cases)));
    }

    private static Formula Ddd() =>
        Parameters(All(s, Vertices, EquivTo(Call("IsDDD", s), And(Unequal(s, Emptyset),
            Unequal(s, Call("univ", Vertex)), Parenthesized(All(w, Vertex, All(x, Vertex,
                All(y, Vertex, When(And(Negate(Member(w, s)), Member(x, s), Member(y, s), Unequal(x, y)),
                    Unequal(Call("detourDistance", w, x), Call("detourDistance", w, y)))))))))));

    private static Formula MaximalOrders() =>
        Parameters(Equal(Orders, SetOf(r, Nat, Bind(Exists, s, Vertices, And(Call("IsDDD", s),
            Parenthesized(All(t, Vertices, When(And(Call("IsDDD", t), SubsetOf(s, t)), SubsetOf(t, s)))),
            Equal(Call("card", s), r))))));

    private static Formula DistanceFormula() =>
        Equal(Call("detourFormula", x, y), Call("ite", Equal(x, y), D(0), Seq(
            Call("max", PX, PY), Minus, Call("min", PX, PY), Plus,
            Call("ite", Or(LeftX, LeftY), d, D(0)), Plus, Call("ite", Or(RightX, RightY), d, D(0)))));

    private static Formula BridgePointSets()
    {
        var term = Seq(a, Plus, q, Cdot, Sp, i);
        var progression = Equal(t, Call("image", Parenthesized(Bind(LambdaLower, i, Nat, term)),
            Call("Icc", D(0), h)));
        var hasProgression = Bind(Exists, a, Nat, Bind(Exists, q, Nat, Bind(Exists, h, Nat,
            And(LeqTo(D(1), h), Call("Odd", q), LeqTo(Seq(a, Plus, q, Cdot, Sp, h), L), progression))));
        return All(L, Nat, All(t, NatSets, EquivTo(Member(t, Call("bridgePointSets", L)),
            Or(Or(Equal(t, Emptyset), Parenthesized(Bind(Exists, a, Nat,
                And(LeqTo(a, L), Equal(t, Singleton(a)))))), Parenthesized(hasProgression)))));
    }

    private static Formula Admissibility() =>
        Parameters(All(s, IntSets, EquivTo(Call("admissible", d, L, s), And(Unequal(s, Emptyset),
            Parenthesized(When(Member(NegativeD, s), Negate(Member(D(0), s)))),
            Parenthesized(When(Member(RightLabel, s), Negate(Member(L, s)))),
            Parenthesized(All(x, Integers, All(y, Integers, All(k, Integers, When(
                And(Member(x, Labels), Member(y, Labels), Member(x, s), Member(y, s), Member(k, Bridge),
                    Equal(Seq(D(2), Cdot, Sp, k), Seq(x, Plus, y))), Member(k, s))))))))));

    private static Formula CandidateFamily() =>
        Parameters(All(s, IntSets, EquivTo(Member(s, Candidates), And(Call("admissible", d, L, s),
            Parenthesized(Bind(Exists, t, NatSets, Bind(Exists, l, Bool, Bind(Exists, b, Bool,
                And(Member(t, Call("bridgePointSets", L)), Equal(s, Call("withSides", d, L, t, l, b)))))))))));

    private static Formula Parameters(Formula body) => All(d, Nat, All(L, Nat, body));
    private static Formula Endpoints(Formula body) => Parameters(All(x, Vertex, All(y, Vertex, body)));
    private static Formula SetOf(Formula variable, Formula type, Formula condition) =>
        Seq(Operatorname, Grp(F.Id("Set"), Dot, F.Id("ofPred")),
            Parenthesized(Bind(LambdaLower, variable, type, condition)));
    private static Formula All(Formula variable, Formula type, Formula body) =>
        Bind(Forall, variable, type, body);
    private static Formula Bind(Formula binder, Formula variable, Formula type, Formula body) =>
        Seq(binder, Sp, Parenthesized(Seq(variable, Colon, type)), Comma, Sp, body);
    private static Formula When(Formula given, Formula body) =>
        Seq(Parenthesized(given), Sp, Implies, Sp, body);
    private static Formula Equal(Formula a, Formula b) => Seq(a, Eq, b);
    private static Formula Unequal(Formula a, Formula b) => Seq(a, Sp, Neq, Sp, b);
    private static Formula LeqTo(Formula a, Formula b) => Seq(a, Sp, Leq, Sp, b);
    private static Formula Member(Formula a, Formula b) => Seq(a, Sp, InMacro, Sp, b);
    private static Formula SubsetOf(Formula a, Formula b) => Seq(a, Sp, Subseteq, Sp, b);
    private static Formula EquivTo(Formula a, Formula b) => Seq(a, Sp, Iff, Sp, b);
    private static Formula Or(Formula a, Formula b) => Seq(Parenthesized(a), Sp, Lor, Sp, Parenthesized(b));
    private static Formula Negate(Formula a) => Seq(Neg, Sp, Parenthesized(a));
    private static Formula Union(Formula a, Formula b) => Seq(a, Sp, Cup, Sp, b);
    private static Formula Singleton(Formula a) => new Formula.SetLiteral([a]);
    private static Formula And(params Formula[] terms) => Seq(
        terms.Skip(1).Aggregate(new[] { terms[0] }, (left, right) => [.. left, Sp, Land, Sp, right]));
    private static Formula Parenthesized(Formula body) => Seq(Open, body, Close);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
}
