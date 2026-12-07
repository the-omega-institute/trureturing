using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.SpanningTree;

internal sealed class HaProblem41Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/SpanningTree/HaProblem41.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/SpanningTree/ha2026adjacentdegree");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An independent degree-sum condition guarantees a spanning tree with bounded adjacent degree sums.",
        H("Ha's Problem 4.1"),
        Blocks(
            Paragraph(Text("Pham Hoang Ha asks whether a connected graph of order n with the following degree-sum "
                + "bound must have a spanning tree with maximum adjacent degree sum at most k + 2. "
                + "This is Problem 4.1 in arXiv:2611.01020v1. The minimum is taken over independent "
                + "sets of size k + 1 and equals positive infinity when no such set exists.")),
            Paragraph(Math(PublishedFormula())),
            Describe.Lean(DescribeId.Create("ha-integer-degree-sum"),
                DeclarationHandle.Create(Prefix + "exists_bounded_spanning_tree_of_integer_degree_sum"),
                H("The sufficient integer threshold"), StatementSource.FromAuthor(TheoremFormula(false)),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The contrapositive supplies an independent set of size k + 1 with ambient "
                    + "degree sum at most the threshold minus one. The hypothesis excludes that set. "
                    + "Subtraction at this natural-number threshold truncates at zero."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("ha-problem-4-1-solution"),
                DeclarationHandle.Create(Prefix + "ha_problem_4_1"),
                H("The published degree-sum condition"), StatementSource.FromAuthor(TheoremFormula(true)),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Here n denotes the cardinality of V, G and T are finite simple graphs "
                    + "on V, d denotes graph degree, and T is a spanning tree because it is a tree on V with "
                    + "edges in G. Multiplying the printed inequality by the positive integer k yields the "
                    + "displayed integer hypothesis. Whenever an independent set of size k + 1 exists, n "
                    + "is at least three and the printed condition implies the rounded sufficient threshold.")),
                Paragraph(Text("When there is no independent set of size k + 1, the universal hypothesis has "
                    + "no instances. The one-vertex tree has no edges. For order two, connectedness gives the "
                    + "unique edge and its endpoints each have tree degree one."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("ha-2026-adjacent-degree-spanning-tree"), ResolutionKind.Proved)))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
    private static Formula Par(Formula value) => Seq(Open, value, Close);
    private static Formula All(Formula name, Formula domain) => Seq(Forall, Sp, Par(Seq(name, Sp, Colon, Sp, domain)), Comma, Sp);
    private static Formula Ex(Formula name, Formula domain) => Seq(Exists, Sp, Par(Seq(name, Sp, Colon, Sp, domain)), Comma, Sp);
    private static Formula Nat => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula PublishedFormula()
    {
        Formula g = F.Id("G"), k = F.Id("k"), n = F.Id("n");
        Formula kp = Seq(k, Plus, D(1));
        Formula sigma = new Formula.Apply(new Formula.Subscript(SigmaLower, kp), [g]);
        Formula delta = new Formula.Apply(new Formula.Subscript(Delta, D(2)), [g]);
        return In(Seq(sigma, Sp, Ge, Sp, new Formula.Fraction(kp, k), Par(Seq(n, Minus, D(2))),
            Plus, D(1), Sp, Longrightarrow, Sp, delta, Sp, Le, Sp, k, Plus, D(2)));
    }

    private static Formula TheoremFormula(bool exact)
    {
        Formula v = F.Id("v"), u = F.Id("u"), vertices = F.Id("V"), i = F.Id("I");
        Formula g = F.Id("G"), t = F.Id("T"), n = F.Id("n"), k = F.Id("k");
        Formula graph = Call("SimpleGraph", vertices);
        Formula degG = new Formula.Apply(new Formula.Subscript(F.Id("d"), g), [v]);
        Formula degTu = new Formula.Apply(new Formula.Subscript(F.Id("d"), t), [u]);
        Formula degTv = new Formula.Apply(new Formula.Subscript(F.Id("d"), t), [v]);
        Formula sum = Seq(new Formula.Subscript(Sum, Seq(v, Sp, InMacro, Sp, i)), Thin, degG);
        Formula nm = Seq(n, Minus, D(2));
        Formula threshold = exact
            ? Seq(Par(Seq(k, Plus, D(1))), Par(nm), Plus, k)
            : Seq(nm, Plus, new Formula.Floor(new Formula.Fraction(nm, k)), Plus, D(1));
        Formula lhs = exact ? Seq(k, Par(sum)) : sum;
        Formula limit = Seq(lhs, Sp, Ge, Sp, threshold);
        Formula premise = Seq(All(i, Call("Finset", vertices)), Call("Independent", g, i), Sp, Land, Sp,
            Call("card", i), Sp, F.Eq, Sp, k, Plus, D(1), Sp, Rightarrow, Sp, limit);
        Formula edgeBound = Seq(All(u, vertices), All(v, vertices), Call("Adj", t, u, v), Sp, Rightarrow,
            Sp, degTu, Plus, degTv, Sp, Le, Sp, k, Plus, D(2));
        Formula result = Seq(Ex(t, graph), t, Sp, Le, Sp, g, Sp, Land, Sp, Call("Tree", t), Sp, Land, Sp,
            Par(edgeBound));
        return Disp(Seq(All(vertices, F.Id("Type")), OpenBracket, Call("Fintype", vertices), CloseBracket, Comma,
            Sp, All(g, graph), All(k, Nat), D(2), Sp, Le, Sp, k, Sp, Land, Sp, Call("Connected", g),
            Sp, Land, Sp, Par(premise), Sp, Longrightarrow, Sp, Par(result)));
    }
}
