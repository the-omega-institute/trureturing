using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.WeightedBurning;

internal sealed class YuCubicRootRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/WeightedBurning/YuCubicRootRefutation.";
    private static readonly LibraryNoteRef Yu = LibraryNoteRef.Create("D5/L/GraphMetrics/yu2026disproving");
    private static readonly LibraryNoteRef Semantics =
        LibraryNoteRef.Create("D5/L/GraphMetrics/abdolimasinan2026vertexweighted");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For every integer q ≥ 2, the two-arm tree with q² core vertices and arms of length q has uniform delay W = 2q + 1 and order n = q²W. It satisfies W < 2∛n, and its weighted burning number exceeds the ceiling ⌈√(nW)⌉ = qW.",
        H("Graph burning at cubic-root delay growth"),
        Blocks(
            Describe.Lean(DescribeId.Create("yu-cubic-root-claim"),
                DeclarationHandle.Create(Prefix + "claim"), H("The cubic-root growth assertion"),
                StatementSource.FromAuthor(Disp(new Formula.Logic(
                    Named("claim"), FormulaLogicOperator.Iff, Group(ClaimBody())))),
                AssessedProvenance.FromLiterature(Yu),
                Blocks(Paragraph(Text(
                    "Question 5.2 asks whether the ceiling bound from Conjecture 1.1 holds whenever the maximum delay is of cubic-root order or smaller. "
                    + "The assertion here is its eventual upper bound on the uniform positive integer delay subclass. "
                    + "The order is card(V), and SimpleGraph(V) gives the finite simple graph on V. "
                    + "The argument h certifies connectedness for the minimum legal completion round burningNumber(h,W)."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("yu-cubic-root-counterexample"),
                DeclarationHandle.Create(Prefix + "cubicRoot_counterexample"), H("An unbounded family of two-arm trees"),
                StatementSource.FromAuthor(Disp(FamilyBody())),
                AssessedProvenance.FromRepo(Yu, Semantics),
                Blocks(
                    Paragraph(Text(
                        "Vertex(s,q) is the product of the core index set of size s and the disjoint choice of a core vertex or a leg and depth. "
                        + "The parameters order(q) and delay(q) are q squared times (2q+1) and 2q+1 respectively. "
                        + "The certificate h gives the tree property and connected(h) extracts its connectedness proof.")),
                    Paragraph(Text(
                        "Yu builds a core path with two pendant paths of length q at each core vertex. The last two vertices of each arm are marked. "
                        + "A radius-zero ball contains at most one marked vertex. A ball of radius at most q minus one centered at a core vertex can reach "
                        + "at most the nearer marked vertex on either of its two arms. A ball of that radius centered off the core meets marked vertices only on its own arm.")),
                    Paragraph(Text(
                        "Under the uniform specialization of the vertex-weighted process, a vertex first active in round r transmits in round r+W. "
                        + "A source is chosen from vertices inactive at the start of the round, with at most one choice. Completion requires every vertex to be active. "
                        + "A walk of length d from a source selected in round i can reach its endpoint by round i+Wd. "
                        + "At deadline qW there are W rounds with radius zero and (q−1)W earlier rounds with radius at most q−1.")),
                    Paragraph(Text(
                        "For W=2q+1 and s=q squared, the source balls cover at most 4q squared minus one marked vertices out of 4q squared. "
                        + "The product of the order and delay is exactly the square of qW. The inequality W squared < 8q squared places W below twice the cubic root of the order."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("yu-cubic-root-refutation"),
                DeclarationHandle.Create(Prefix + "result"), H("Refutation of the growth clause of Question 5.2"),
                StatementSource.FromAuthor(Disp(new Formula.Not(Named("claim")))),
                AssessedProvenance.FromRepo(Yu, Semantics),
                Blocks(Paragraph(Text(
                    "The positive constant C=2 works for the delay bound of every member of the family. Its order tends to infinity, "
                    + "so for each proposed threshold N there is a tree above that threshold whose minimum completion round exceeds the ceiling. "
                    + "The fixed-delay questions for 2, 3 and 4 remain separate."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("yu-2026-weighted-graph-burning-cubic-root"),
                    ResolutionKind.Refuted)))));

    private static Formula Named(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Named(name), [.. args]);
    private static Formula Group(Formula term) => Seq(Open, term, Close);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Exists(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Implies(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);
    private static Formula Product(Formula left, Formula right) => Seq(left, Sp, Cdot, Sp, right);
    private static Formula Root(Formula order) => Call("cbrt", order);
    private static Formula Ceiling(Formula order, Formula weight) => Call("ceil", Call("sqrt", Product(order, weight)));

    private static Formula ClaimBody()
    {
        Formula c = F.Id("C"), n = F.Id("N"), v = F.Id("V"), w = F.Id("W");
        Formula g = F.Id("G"), h = F.Id("h"), card = Call("card", v);
        Formula conclusion = All("G", Call("SimpleGraph", v), All("h", Call("Connected", g),
            Le(Call("burningNumber", h, w), Ceiling(card, w))));
        Formula bounds = Implies(Le(n, card), Implies(Lt(D(0), w),
            Implies(Le(w, Product(c, Root(card))), conclusion)));
        Formula finite = Seq(OpenBracket, Call("Fintype", v), CloseBracket, Sp, All("W", Named("Nat"), bounds));
        return All("C", Named("Real"), Implies(Lt(D(0), c),
            Exists("N", Named("Nat"), All("V", Named("Type"), finite))));
    }

    private static Formula FamilyBody()
    {
        Formula q = F.Id("q"), g = F.Id("G"), h = F.Id("h");
        Formula vertices = Call("Vertex", new Formula.Power(q, D(2)), q);
        Formula n = Call("order", q), w = Call("delay", q), deadline = Product(q, w);
        Formula clauses = And(Eq(Call("card", vertices), n),
            And(Lt(D(0), w), And(Lt(w, Product(D(2), Root(n))),
                And(Eq(Ceiling(n, w), deadline),
                    Lt(deadline, Call("burningNumber", Call("connected", h), w))))));
        return All("q", Named("Nat"), Implies(Le(D(2), q),
            Exists("G", Call("SimpleGraph", vertices), Exists("h", Call("IsTree", g), clauses))));
    }
}
