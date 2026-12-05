using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Cactus;

internal sealed class CycleGraftDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Cactus/CycleGraft.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A strict estimate for marked-cycle gaps gives an algebraic graft comparison. When the coefficients agree with connected induced-set counts, the comparison gives a strict decrease. A one-vertex separation gives the corresponding local attachment identities.",
        H("Cycle gaps and connected-set grafting"),
        Blocks(
            Node("gap", "Strict marked-cycle gap", "strict_cycle_gap", Gap(),
                "The function sumChooseTwo sums choose(j, 2) over the entries j of the complementary gap list. For cyclic gap data, a proper connected induced set containing the marks omits an interval in one gap. If the inserted site has positive distances r and s to its bounding marks, exactly r times s omitted intervals contain it. The arithmetic estimate holds for k at least two, with a singleton gap, a gap of length at least delta where min(r,s) is at most delta, or any two-piece list. Singleton and two-piece entries may be zero. The two-piece proof uses the parity of k and r+s to bound the product r times s against the complementary interval count."),
            Node("excess", "Rooted excess of a chain", "chainExcess", Chain(),
                "A bridge adds one. A cycle multiplies the previous excess by c+1 and adds q. Here q is the excess through one cycle terminal, and c+1 is the count through both antipodal terminals.",
                DescribeRole.Definition),
            Node("graft", "Strict comparison for the smaller-chain graft", "strict_graft_of_marked_gaps", Graft(),
                "For k at least three, at each positively weighted set of required sites the gap inequality is multiplied by the product of the corresponding branch excesses. A positive weight, supplied by the parent singleton in the branching-cycle application, gives strictness. Only positive-weight indices need gap data. For k at most two the chain excess is invariant under reversal because c is zero, and the joint excess is positive by the positive-weight premise. The constant coefficients are q and q minus delta times the natural difference k minus delta. The product is bounded by the floor of k squared over four, including when that difference is zero. In the chain recurrence only bridges can make the two terminal excesses differ. The squared distance bound and the estimate on the reversed bridge contribution give the displayed strict comparison. In the branching-cycle reduction for arXiv:2612.02504v1, Section 5.3(3), the comparison gives old minus new strictly positive once the gap counts and chain recurrence are identified with the graph counts. In that application x and y are the two rooted excesses of the remaining core, z is its excess through both sites, and v is the second detached chain's rooted excess."),
            Node("rooted-sets", "Connected induced sets through a root", "RootedSets",
                GraphSets(true),
                "The carrier of the induced graph is the vertex subset S. The connectedness predicate includes nonemptiness.",
                DescribeRole.Definition),
            Node("rooted-product", "Rooted count at a one-vertex separation", "rooted_count_at_cut",
                CutCount(false),
                "Restrict a connected set through the root to each side. A walk projects to each side by sending the opposite side to the root and deleting any resulting stationary steps. The inverse takes the union of the two restrictions. The unique shared root and the absence of edges between exclusive sides make these operations inverse. The product holds on arbitrary vertex types with Nat.card, which assigns zero to infinite types."),
            Node("connected-sets", "Connected induced vertex sets", "ConnectedSets",
                GraphSets(false),
                "Each vertex set contributes once regardless of how many spanning subgraphs it has.",
                DescribeRole.Definition),
            Node("attachment", "Total connected-set count at a one-vertex separation", "connected_count_at_cut",
                CutCount(true),
                "A connected set either contains the root and splits into two rooted sets, or avoids the root and lies on exactly one side. Finiteness of the union makes each counting family finite, so the disjoint partition gives ordinary addition of their cardinalities. The identity supplies the local attachment count in the bundle comparison and the rooted chain graft.")),
        []));

    private static DocumentBlock Node(string id, string title, string declaration, Formula formula,
        string prose, DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create("cactus-" + id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);

    private static Formula Id(string name) => F.Id(name);
    private static Formula P(Formula value) => Seq(Open, value, Close);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(Id(name))), [.. args]);
    private static Formula Nat => Seq(Mathbb, Grp(Id("N")));
    private static Formula Bool => Call("Bool");
    private static Formula List(Formula type) => Call("List", type);
    private static Formula Set(Formula type) => Call("Set", type);
    private static Formula Bind(Formula quantifier, Formula name, Formula type, Formula body) =>
        Seq(quantifier, Sp, P(Seq(name, Sp, Colon, Sp, type)), Comma, Sp, body);
    private static Formula All(Formula name, Formula type, Formula body) => Bind(Forall, name, type, body);
    private static Formula Some(Formula name, Formula type, Formula body) => Bind(Exists, name, type, body);
    private static Formula Rel(Formula a, Formula r, Formula b) => Seq(a, Sp, r, Sp, b);
    private static Formula And(Formula a, Formula b) => Rel(P(a), Land, P(b));
    private static Formula Or(Formula a, Formula b) => Rel(P(a), Lor, P(b));
    private static Formula Imp(Formula a, Formula b) => Rel(P(a), Longrightarrow, b);
    private static Formula Add(Formula a, Formula b) => Rel(a, Plus, b);
    private static Formula Sub(Formula a, Formula b) => Rel(a, Minus, b);
    private static Formula Mul(Formula a, Formula b) => Rel(a, Cdot, b);
    private static Formula Pow(Formula a, Formula b) => new Formula.Power(a, b);
    private static Formula Members(params Formula[] names) => Seq(OpenBracket, Join(names), CloseBracket);
    private static Formula Join(Formula[] names) =>
        names.Skip(1).Aggregate(names[0], (left, right) => Seq(left, Comma, Sp, right));
    private static Formula Positive(Formula n) => Rel(D(0), Lt, n);
    private static Formula Choose(Formula n) => Call("choose", n, D(2));
    private static Formula Quarter(Formula n) => Seq(Lfloor, Sp, Pow(n, D(2)), Slash, D(4), Rfloor);
    private static Formula GapCount(Formula r, Formula s, Formula g) =>
        Add(Add(D(1), Choose(P(Add(r, s)))), Call("sumChooseTwo", g));
    private static Formula GapShape(Formula r, Formula s, Formula delta, Formula g)
    {
        Formula j = Id("j"), p = Id("p"), w = Id("w");
        return Or(Some(j, Nat, Rel(g, Eq, Members(j))),
            Or(And(Rel(Call("min", r, s), Le, delta),
                    Some(j, Nat, And(Rel(j, InMacro, g), Rel(delta, Le, j)))),
                Some(Join([p, w]), Nat, Rel(g, Eq, Members(p, w)))));
    }

    private static Formula Gap()
    {
        Formula k = Id("k"), r = Id("r"), s = Id("s"), d = DeltaLower, g = Id("g");
        return All(Join([k, r, s, d]), Nat, All(g, List(Nat),
            Imp(And(Rel(D(2), Le, k),
                    And(Rel(k, Eq, Add(Add(r, s), Call("sum", g))), GapShape(r, s, d, g))),
                Rel(Mul(Choose(k), P(Mul(r, s))), Lt, Mul(Quarter(k), P(GapCount(r, s, g)))))));
    }

    private static Formula Excess(Formula q, Formula c, Formula word) =>
        Call("chainExcess", q, c, word);

    private static Formula Chain()
    {
        Formula q = Id("q"), c = Id("c"), a = Id("A");
        return All(Join([q, c]), Nat, All(a, List(Bool),
            And(Rel(Excess(q, c, Seq(OpenBracket, CloseBracket)), Eq, D(0)),
                And(Rel(Excess(q, c, Call("cons", Call("false"), a)), Eq,
                        Add(D(1), Excess(q, c, a))),
                    Rel(Excess(q, c, Call("cons", Call("true"), a)), Eq,
                        Add(q, Mul(P(Add(c, D(1))), Excess(q, c, a))))))));
    }

    private static Formula Let(Formula n, Formula value, Formula body) =>
        Seq(Seq(Mathrm, Grp(Id("let"))), Sp, Rel(n, Eq, value), Comma, Sp, body);

    private static Formula Graft()
    {
        Formula i = Id("i"), index = Id("I"), marks = Id("M"), weight = Id("w");
        Formula k = Id("k"), d = DeltaLower, r = Id("r"), s = Id("s"), g = Id("g");
        Formula a = Id("A"), v = Id("v"), y = Id("y"), q = Id("q"), c = Id("c");
        Formula x = Id("x"), z = Id("z"), u = Id("u"), t = Id("T");
        Formula wi = new Formula.Apply(weight, [i]);
        Formula ri = new Formula.Apply(r, [i]);
        Formula si = new Formula.Apply(s, [i]);
        Formula gi = new Formula.Apply(g, [i]);
        Formula ti = new Formula.Apply(t, [i]);
        Formula AtMarks(Formula f) => All(i, index, Imp(And(Rel(i, InMacro, marks), Positive(wi)), f));
        Formula WeightedSum(Formula f) =>
            Seq(new Formula.Subscript(Sum, Rel(i, InMacro, marks)), Sp, Mul(wi, f));
        Formula hypotheses = And(Some(i, index, And(Rel(i, InMacro, marks), Positive(wi))),
            And(AtMarks(Rel(k, Eq, Add(Add(ri, si), Call("sum", gi)))),
                AtMarks(GapShape(ri, si, d, gi))));
        Formula beta = Pow(P(Add(c, D(1))), Call("countTrue", a));
        Formula comparison = Rel(
            Mul(P(Add(Excess(q, c, Call("reverse", a)), Mul(beta, v))), Call("min", x, y)), Lt,
            Add(Add(Mul(u, x), Mul(v, y)), Mul(Mul(u, v), z)));
        Formula body = Let(q, Choose(k), Let(c, Sub(q, Quarter(k)),
            Let(u, Excess(q, c, a), Imp(And(Positive(u), Rel(u, Le, v)),
                Let(t, Seq(i, Sp, Mapsto, Sp, GapCount(ri, si, gi)),
                    Let(x, Add(q, WeightedSum(ti)),
                        Let(z, Add(Sub(q, Mul(d, P(Sub(k, d)))), WeightedSum(P(Sub(ti, Mul(ri, si))))),
                            comparison)))))));
        return All(index, Id("Type"), All(marks, Call("Finset", index),
            All(weight, Rel(index, To, Nat), All(Join([k, d]), Nat,
                All(Join([r, s]), Rel(index, To, Nat), All(g, Rel(index, To, List(Nat)),
                    All(a, List(Bool), All(Join([v, y]), Nat, Imp(hypotheses, body)))))))));
    }

    private static Formula GraphSets(bool rooted)
    {
        Formula v = Id("V"), g = Id("G"), a = Id("a"), u = Id("U"), s = Id("S");
        Formula conn = Call("Connected", Call("induce", g, s));
        Formula predicate = And(Rel(s, Subseteq, u), rooted ? And(Rel(a, InMacro, s), conn) : conn);
        Formula value = Seq(OpenBrace, Rel(s, Colon, Set(v)), Sp, Mid, Sp, predicate, CloseBrace);
        Formula body = All(u, Set(v), Rel(rooted ? Call("RootedSets", g, a, u) :
            Call("ConnectedSets", g, u), Eq, value));
        return All(v, Id("Type"), All(g, Call("SimpleGraph", v), rooted ? All(a, v, body) : body));
    }

    private static Formula CutCount(bool total)
    {
        Formula v = Id("V"), g = Id("G"), a = Id("a"), l = Id("L"), r = Id("R");
        Formula x = Id("x"), y = Id("y");
        Formula R(Formula side) => Call("card", Call("RootedSets", g, a, side));
        Formula N(Formula side) => Call("card", Call("ConnectedSets", g, side));
        Formula Delete(Formula side) => Rel(side, Setminus, Seq(OpenBrace, a, CloseBrace));
        Formula union = Rel(l, Cup, r);
        Formula product = Mul(R(l), R(r));
        Formula count = total
            ? Rel(N(union), Eq, Add(product, P(Add(N(Delete(l)), N(Delete(r))))))
            : Rel(R(union), Eq, product);
        Formula intersection = All(x, v, Imp(And(Rel(x, InMacro, l), Rel(x, InMacro, r)), Rel(x, Eq, a)));
        Formula cross = All(Join([x, y]), v,
            Imp(And(Rel(x, InMacro, l), And(Rel(y, InMacro, r), Call("Adj", g, x, y))),
                Or(Rel(x, Eq, a), Rel(y, Eq, a))));
        Formula hypotheses = And(Rel(a, InMacro, l), And(Rel(a, InMacro, r), And(intersection, cross)));
        if (total)
            hypotheses = And(Call("Finite", union), hypotheses);
        return All(v, Id("Type"), All(g, Call("SimpleGraph", v), All(a, v,
            All(Join([l, r]), Set(v), Imp(hypotheses, count)))));
    }
}
