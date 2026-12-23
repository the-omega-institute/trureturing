using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.SpanningTree;

internal sealed class AdjacentDegreeExtremalDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A connected graph with no bounded spanning tree has an independent set of small degree sum.",
        H("The independent degree-sum witness"),
        Blocks(Describe.Lean(DescribeId.Create("ha-independent-degree-sum-witness"),
            DeclarationHandle.Create("D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeExtremal."
                + "exists_independent_degree_sum_le_of_no_bounded_spanning_tree"),
            H("The sharp independent-set witness"),
            StatementSource.FromAuthor(Statement()), AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("Let n be the order of the finite connected simple graph G. Write B(k,T) when "
                    + "T is a tree on V with edges in G and its tree degrees sum to at most k + 2 along "
                    + "each edge. The independent witness measures degrees in G. Natural subtraction "
                    + "truncates at zero. The witness itself forces n at least k + 1.")),
                Paragraph(Text("Choose an admissible partial tree of maximum order p and then minimize its "
                    + "leaf count. A vertex of degree k + 1 forces a saturated star. Rerouting a leaf "
                    + "through a second leaf, or replacing a leaf by an outside vertex adjacent to another "
                    + "leaf, would decrease the number of leaves. The k + 1 star leaves form "
                    + "an independent set whose only ambient neighbor is the center.")),
                Paragraph(Text("In the remaining case all tree degrees are at most k. Subdivision and two-edge "
                    + "exchanges force the old neighbors of an outside vertex to be independent in the tree "
                    + "and give tight neighbors for a Hall matching. The tree-edge count bounds the "
                    + "number of old neighbors by the floor of (p − 1)/k.")),
                Paragraph(Text("A tight edge at the boundary determines k branches. For k = 2 the tree is a path "
                    + "and its endpoints give the leaf estimate. For larger k, choose one leaf per branch. "
                    + "Exchanges at the boundary and across branch stems exclude incidences to slack vertices. "
                    + "If a leaf from another branch is adjacent to a vertex beyond the branch root on the "
                    + "selected path, that vertex's predecessor on the path has degree two. Disjoint groups "
                    + "around tight edges and the surplus in off-path subtrees "
                    + "pay for multiple incidences. If a degree-two endpoint of the tight edge has a multiply "
                    + "occupied branch root, include that endpoint in the path and use the saving at the two "
                    + "endpoints. These estimates give total ambient leaf degree at most p − 1.")),
                Paragraph(Text("The leaves are independent and have no outside neighbors. Adding an outside "
                    + "vertex contributes at most the floor of (p − 1)/k plus n − p − 1. The full independent "
                    + "degree-sum bound is attained "
                    + "by the complete bipartite graph with sides m and (k − 1)m + 2, for m at least k + 1. "
                    + "Its small side supplies at most km edges in any tree with all degrees at most k, "
                    + "while a spanning tree requires km + 1. A tree of this order cannot be a saturated star."))),
            DescribeRole.Theorem))));

    private static Formula Apply(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
    private static Formula Par(Formula f) => Seq(Open, f, Close);
    private static Formula Bind(Formula quantifier, Formula name, Formula domain) =>
        Seq(quantifier, Sp, Par(Seq(name, Sp, Colon, Sp, domain)), Comma, Sp);

    private static Formula Statement()
    {
        Formula v = F.Id("v"), vertices = F.Id("V"), g = F.Id("G"), t = F.Id("T");
        Formula k = F.Id("k"), n = F.Id("n"), i = F.Id("I");
        Formula graph = Apply("SimpleGraph", vertices);
        Formula nm = Seq(n, Sp, Minus, Sp, D(2));
        Formula degree = new Formula.Apply(new Formula.Subscript(F.Id("d"), g), [v]);
        Formula excludesTree = Seq(Neg, Par(Seq(Bind(Exists, t, graph), Apply("B", k, t))));
        Formula sum = Seq(new Formula.Subscript(Sum, Seq(v, Sp, InMacro, Sp, i)), Thin, degree);
        return Disp(Seq(Bind(Forall, vertices, F.Id("Type")), OpenBracket, Apply("Fintype", vertices),
            CloseBracket, Comma, Sp, Bind(Forall, g, graph),
            Bind(Forall, k, Seq(Mathbb, Grp(F.Id("N")))),
            D(2), Sp, Le, Sp, k, Sp, Land, Sp, Apply("Connected", g), Sp, Land, Sp, excludesTree,
            Sp, Longrightarrow, Sp,
            Par(Seq(Bind(Exists, i, Apply("Finset", vertices)), Apply("Independent", g, i), Sp, Land, Sp,
                Apply("card", i), Sp, F.Eq, Sp, k, Plus, D(1), Sp, Land, Sp, sum, Sp, Le, Sp,
                nm, Plus, new Formula.Floor(new Formula.Fraction(nm, k))))));
    }
}
