using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.ForestFibres;

internal sealed class SignedForestFibreDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphInvariants/caofu2026negative");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The signed sum of covered successor maps on a finite forest detects separated marks.",
        H("Signed successor-map fibres of finite forests"),
        Blocks(Describe.Lean(
            DescribeId.Create("signed-forest-fibre"),
            DeclarationHandle.Create(
                "D5/S3/Combinatorics/Graph/ForestFibres/SignedForestFibre.signedMass_forest"),
            H("The signed fibre identity"),
            StatementSource.FromAuthor(Identity()),
            AssessedProvenance.FromLiterature(Source),
            Blocks(
                Paragraph(Text("Let V be any finite vertex type, including the empty type, H an acyclic simple graph on V, and W any set of vertices. An assignment is an actual function f from V to Option V: every value some u is adjacent to its source, every marked vertex has value none, and every edge has at least one of its two orientations selected. Opposite arcs are allowed, indegree is unrestricted, and unmarked sinks are allowed.")),
                Paragraph(Text("The mutual graph has adjacency f(u) = some v and f(v) = some u. Its unordered edge cardinality m(f) counts each opposite pair once. The sum over all actual assignments of the integer weight (-1)^m(f) is one exactly when no connected component contains two distinct marks, and is zero otherwise.")),
                Paragraph(Text("Simple-path forcing reconstructs any covered map from a sink. Unique paths construct the vertex-rooted maps. If a tree map has no sink or mutual edge, its outgoing arcs inject vertices into unordered edges, contradicting the tree edge count. Erasing one arrow of a mutual pair creates a sink without losing coverage. This proves a genuine equivalence between unmarked tree assignments and the disjoint union of vertices and unordered edges; the two strata have weights one and minus one. The tree mass is therefore the Euler characteristic one.")),
                Paragraph(Text("A mark fixes its component's unique sink. Incompatible marks make the actual fibre empty. Restriction and gluing are inverse on the original Option-valued functions. An explicit dependent-sum equivalence partitions the actual mutual edges over connected components, so their counts add and their signs multiply. Finite-sum reindexing and the product-of-sums identity then give the forest formula. On an empty carrier there is one empty function, no mutual edges, and an empty product equal to one.")),
                Paragraph(Text("Ying Cao and Houshan Fu's Lemma 3.2 in arXiv:2610.36749v1 supplies the fixed-forest fibre argument. This theorem states that argument for arbitrary finite forests and arbitrary marked sets. It does not assert the paper's full bipartite graph count, negative correlation, a general c1 formula, or mathematical novelty."))),
            DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] arguments)
    {
        var items = new List<Formula> { F.Id(name), Open };
        for (var i = 0; i < arguments.Length; i++)
        {
            if (i != 0) items.Add(Comma);
            items.Add(arguments[i]);
        }
        items.Add(Close);
        return Seq([.. items]);
    }

    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Implies(Formula left, Formula right) =>
        new Formula.Logic(Seq(Open, left, Close), FormulaLogicOperator.Implies,
            Seq(Open, right, Close));

    private static Formula Identity()
    {
        var v = F.Id("V");
        var h = F.Id("H");
        var w = F.Id("W");
        var u = F.Id("u");
        var x = F.Id("v");
        var separated = All("u", w, All("v", w,
            Implies(Call("Reachable", h, u, x), Eq(u, x))));
        var result = Eq(Call("signedMass", h, w), Call("ite", separated, D(1), D(0)));
        return Disp(All("V", Call("Type"), Seq(OpenBracket, Call("Fintype", v), CloseBracket,
            All("H", Call("SimpleGraph", v), All("W", Call("Set", v),
                Implies(Call("IsAcyclic", h), result))))));
    }
}
