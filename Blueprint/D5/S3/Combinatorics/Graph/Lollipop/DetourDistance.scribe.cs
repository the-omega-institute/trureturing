using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Lollipop;

internal sealed class DetourDistanceDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Lollipop/DetourDistance.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/alsinai2026detour");
    private static readonly Formula Nat = Seq(Mathbb, Grp(F.Id("N")));
    private static readonly Formula d = F.Id("d");
    private static readonly Formula n = F.Id("n");
    private static readonly Formula x = F.Id("x");
    private static readonly Formula y = F.Id("y");
    private static readonly Formula w = F.Id("w");
    private static readonly Formula s = F.Id("S");
    private static readonly Formula t = F.Id("T");
    private static readonly Formula p = F.Id("p");
    private static readonly Formula ell = F.Id("L");
    private static readonly Formula r = F.Id("r");
    private static readonly Formula Vertex = Call("Vertex", d, n);
    private static readonly Formula Vertices = Call("Finset", Vertex);
    private static readonly Formula Graph = Call("lollipop", d, n);
    private static readonly Formula Orders = Call("maximalOrders", d, n);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The least order of an inclusion-maximal detour different-distance set in a lollipop.",
        H("The Lower Detour Different-Distance Number of Lollipops"),
        Blocks(
            Paragraph(DefinitionDsl.Text(
                "Problem 4.3 asks for the lower detour different-distance number of lollipops, among "
                + "other graph families. In the notation of Theorem 2.8, this theorem takes a clique "
                + "of order d+1 with a pendant path of n edges.")),
            Node("vertex", "Vertex labels", "Vertex",
                Parameters(Equal(Vertex, Call("Fin", Add(Add(d, n), D(1))))),
                "The attachment has label d. The other clique vertices have smaller labels.",
                DescribeRole.Definition),
            Node("graph", "Lollipop adjacency", "lollipop", Endpoints(Adjacency()),
                "Distinct clique vertices are adjacent. Along the attached path, adjacency joins successive labels.",
                DescribeRole.Definition),
            Node("path-lengths", "Simple-path lengths", "pathLengths",
                Endpoints(Equal(Call("pathLengths", x, y), PathLengths())),
                "Walk lengths count edges. IsPath requires that the support list has no repeated vertices.",
                DescribeRole.Definition),
            Node("detour-distance", "Detour distance", "detourDistance",
                Endpoints(Equal(Call("detourDistance", x, y), Call("sSup", Call("pathLengths", x, y)))),
                "A simple walk between old vertices avoids a newly attached terminal leaf. A simple walk "
                + "starting at that leaf uses its unique incident edge and continues as a simple walk "
                + "in the old graph. In the base clique, a simple walk between distinct endpoints "
                + "can visit every vertex. The nil walk gives length zero on the diagonal.",
                DescribeRole.Definition),
            Node("distance-formula", "Longest simple-walk length", "detourFormula",
                Endpoints(Equal(Call("detourFormula", x, y), DistanceFormula())),
                "The terminal-leaf recurrence proves that this value belongs to the set of native "
                + "simple-walk lengths and bounds every member of that set.",
                DescribeRole.Definition),
            Node("ddd-set", "Detour different-distance sets", "IsDDD", Ddd(),
                "Definition 1.1 requires every outside vertex to distinguish every two selected vertices.",
                DescribeRole.Definition),
            Node("maximal-orders", "Maximal-set orders", "maximalOrders", MaximalOrders(),
                "The universal clause ranges over all detour different-distance supersets.",
                DescribeRole.Definition),
            Node("lower-formula", "Values by clique and path size", "lowerFormula",
                Parameters(Equal(Call("lowerFormula", d, n), LowerValue())),
                "The four branches compare the number d of nonattachment clique vertices with the tail length n.",
                DescribeRole.Definition),
            Node("lower-detour-number", "Least maximal order", "lower_detour_different_distance",
                Parameters(When(And(LeqTo(D(2), d), LeqTo(D(1), n)),
                    Call("IsLeast", Orders, LowerValue()))),
                "The pendant path is the unique maximal set with no nonattachment clique vertex. "
                + "Every other maximal set selects one such vertex and a set of positive tail indices. "
                + "Collisions force integer midpoints and force k to be selected when an index d+2k "
                + "is selected. Consecutive selected indices therefore have a common odd gap, "
                + "and index d is excluded. For n at most d the largest feasible interval gives "
                + "the least order when d is at least three. For 3 ≤ d < n, the proof chooses "
                + "an odd prime p and a pair a, b = a+p with 1 ≤ a < d < b ≤ n, a of the same "
                + "parity as d, a ≤ p, and b+p > n. Since a is below d and b has parity opposite "
                + "to d, the pair avoids the mixed-index closure trigger. Any feasible progression "
                + "containing the pair has positive gap dividing p. Gap 1 would include the "
                + "forbidden index d. With gap p, a and b exhaust the progression because "
                + "a−p ≤ 0 and b+p > n. For d = 2 and n ≥ 1, the proof chooses an odd prime p "
                + "with n+2 < 2p and p ≤ n+2. The upper bound places the positive index p−2 on "
                + "the tail, with p = 3 giving index 1 when n = 1. Any feasible progression of "
                + "at least two terms has first index s and gap c = s+2. Containing p−2 then "
                + "forces c to divide p. Since c > 1, the gap must be p and the second index "
                + "2p−2 exceeds n. Thus the singleton supplies a maximal set of order two.",
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("alsinai-ahmed-lollipop-lower-detour-number"),
                    ResolutionKind.Proved)))));

    private static DocumentBlock Node(string id, string title, string declaration, Formula formula,
        string prose, DescribeRole role, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration), H(title),
            StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(DefinitionDsl.Text(prose))), role, resolution);

    private static Formula Adjacency()
    {
        var vx = Call("val", x);
        var vy = Call("val", y);
        var clique = And(LeqTo(vx, d), LeqTo(vy, d));
        var consecutive = Or(Equal(Add(vx, D(1)), vy), Equal(Add(vy, D(1)), vx));
        var tail = And(LeqTo(d, vx), LeqTo(d, vy), Paren(consecutive));
        return Seq(Call("Adj", Graph, x, y), Sp, Iff, Sp,
            And(Unequal(x, y), Paren(Or(Paren(clique), Paren(tail)))));
    }

    private static Formula PathLengths() =>
        SetOf(ell, Nat, Bind(Exists, p, Call("Walk", Graph, x, y),
            And(Call("IsPath", p), Equal(Call("length", p), ell))));

    private static Formula DistanceFormula()
    {
        var vx = Call("val", x);
        var vy = Call("val", y);
        return Call("ite", Equal(x, y), D(0),
            Call("ite", Or(Less(vx, d), Less(vy, d)), Call("max", d, Call("max", vx, vy)),
                Add(Paren(Subtract(vx, vy)), Paren(Subtract(vy, vx)))));
    }

    private static Formula Ddd()
    {
        var outside = Negate(Member(w, s));
        var conditions = And(outside, Member(x, s), Member(y, s), Unequal(x, y));
        var distinct = Unequal(Call("detourDistance", w, x), Call("detourDistance", w, y));
        return Parameters(All(s, Vertices, Seq(Call("IsDDD", s), Sp, Iff, Sp,
            And(Unequal(s, Emptyset), Unequal(s, Call("univ", Vertex)),
                Paren(All(w, Vertex, All(x, Vertex, All(y, Vertex, When(conditions, distinct)))))))));
    }

    private static Formula MaximalOrders()
    {
        var maximal = All(t, Vertices, When(And(Call("IsDDD", t), Subset(s, t)), Subset(t, s)));
        return Parameters(Equal(Orders, SetOf(r, Nat, Bind(Exists, s, Vertices,
            And(Call("IsDDD", s), Paren(maximal), Equal(Call("card", s), r))))));
    }

    private static Formula LowerValue() =>
        Call("ite", Equal(d, D(2)), D(2),
            Call("ite", Less(n, d), Add(n, D(1)),
                Call("ite", Equal(n, d), d, D(3))));

    private static Formula Parameters(Formula body) => All(d, Nat, All(n, Nat, body));
    private static Formula Endpoints(Formula body) => Parameters(All(x, Vertex, All(y, Vertex, body)));
    private static Formula SetOf(Formula variable, Formula type, Formula condition) =>
        Seq(Operatorname, Grp(F.Id("Set"), Dot, F.Id("ofPred")),
            Paren(Bind(LambdaLower, variable, type, condition)));
    private static Formula All(Formula variable, Formula type, Formula body) =>
        Bind(Forall, variable, type, body);
    private static Formula Bind(Formula binder, Formula variable, Formula type, Formula body) =>
        Seq(binder, Sp, Paren(Seq(variable, Colon, type)), Comma, Sp, body);
    private static Formula When(Formula given, Formula body) => Seq(Paren(given), Sp, Implies, Sp, body);
    private static Formula Equal(Formula a, Formula b) => Seq(a, Eq, b);
    private static Formula Add(Formula a, Formula b) => Seq(a, Plus, b);
    private static Formula Subtract(Formula a, Formula b) => Seq(a, Minus, b);
    private static Formula Member(Formula a, Formula b) => Seq(a, Sp, InMacro, Sp, b);
    private static Formula Unequal(Formula a, Formula b) => Seq(a, Sp, Neq, Sp, b);
    private static Formula Less(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula LeqTo(Formula a, Formula b) => Seq(a, Sp, Leq, Sp, b);
    private static Formula Subset(Formula a, Formula b) => Seq(a, Sp, Subseteq, Sp, b);
    private static Formula Or(Formula a, Formula b) => Seq(a, Sp, Lor, Sp, b);
    private static Formula Negate(Formula body) => Seq(Neg, Sp, Paren(body));
    private static Formula And(params Formula[] terms) => Seq(
        terms.Skip(1).Aggregate(new[] { terms[0] }, (left, right) => [.. left, Sp, Land, Sp, right]));
    private static Formula Paren(Formula body) => Seq(Open, body, Close);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
}
