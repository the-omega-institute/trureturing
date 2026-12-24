using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.VertexConnectivity;

internal sealed class FragmentsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/VertexConnectivity/Fragments.";
    private static readonly LibraryNoteRef Paper =
        LibraryNoteRef.Create("D5/L/GraphMetrics/basicpotocnik2026twoedgeorbits");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Minimum vertex separators give fragments whose smallest members are permuted by graph automorphisms.",
        H("Fragments of minimum vertex separators"),
        Blocks(
            Paragraph(Text("The external boundary of a vertex set consists of its neighbors outside the set. "
                + "The opposite side omits the set and its boundary. A fragment has two nonempty sides "
                + "and an external boundary of minimum separator size. An atom minimizes the size of the "
                + "fragment itself. The boundary arguments follow Lemmas 12–14 and Corollary 15 of "
                + "Bašić and Potočnik. The atom results draw on Watkins's Theorem 1 and Lemma 3.5 "
                + "and Mader's Satz 1 and Korollar 1, with Mader's 1970 Lemma 1 as a parallel reference.")),
            Node("boundary-submodular", "Submodularity of the boundary", "boundary_submodular",
                "Bašić and Potočnik's Lemma 13 cites Jackson and Jordán's Proposition 2.2. "
                + "Closed neighborhoods preserve unions and send intersections into intersections. "
                + "Subtract the cardinalities of the sets to obtain the inequality.", true),
            Node("boundary-separates", "The boundary separates the two sides", "boundary_separates",
                "In the graph induced on the surviving vertices, the first side is closed under adjacency. "
                + "A walk from that side therefore cannot reach the opposite side.", false),
            Node("atom-exists", "An atom exists below the common degree",
                "exists_atom_of_vertexConnectivity_lt_degree",
                "The separator convention allows at most one surviving vertex. A deletion of that kind "
                + "uses at least the common degree in vertices. Below the degree, use minimum cut attainment "
                + "and take the component of one of two surviving unreachable vertices using CutReach. "
                + "The component gives a fragment, and minimizing fragment size gives an atom.", false),
            Node("opposite-fragment", "The opposite side has the same boundary", "opposite_fragment",
                "The opposite side has no edges into the original side. Its boundary is contained "
                + "in the original boundary and minimality of the cut makes the two boundaries equal.", true),
            Node("atom-contained-in-fragment", "An atom meeting a fragment is contained in it",
                "subset_of_inter_nonempty",
                "Submodularity bounds the boundary of the intersection. If the union had an empty "
                + "opposite side, the size of the opposite fragment would instead force the union "
                + "boundary to be too large. The intersection is a fragment and minimality forces containment.",
                true),
            Node("atoms-disjoint", "Intersecting atoms coincide", "eq_of_inter_nonempty",
                "Containment and equality of atom sizes give equality.", true),
            Node("atom-in-boundary", "An atom meeting a boundary lies in it", "subset_boundary_of_mem",
                "An atom meeting either side of a fragment would be contained in that side, "
                + "away from the boundary.", true),
            Node("atom-map", "Automorphisms preserve atoms", "map",
                "A graph automorphism carries external boundaries and opposite sides to their images. "
                + "The inverse preserves the size comparison with all fragments.", true))));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        bool sourceLemma) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.FromAuthor(Disp(Statement(declaration))),
            sourceLemma ? AssessedProvenance.FromLiterature(Paper) : AssessedProvenance.FromRepo(Paper),
            Blocks(Paragraph(Text(prose))), DescribeRole.Lemma);

    private static Formula Statement(string declaration)
    {
        var g = F.Id("G");
        var a = F.Id("A");
        var b = F.Id("B");
        var f = F.Id("F");
        var v = F.Id("v");
        var k = Call("vertexConnectivity", g);
        var d = F.Id("d");
        var aut = F.Id("phi");
        Formula Boundary(Formula x) => Call("boundary", g, x);
        Formula Opposite(Formula x) => Call("opposite", g, x);
        Formula Atom(Formula x) => Call("IsAtom", g, x);
        Formula Fragment(Formula x) => Call("IsFragment", g, x);
        Formula Nonempty(Formula x) => Call("Nonempty", x);
        Formula Intersection(Formula x, Formula y) => Call("Inter", x, y);
        Formula Cardinality(Formula x) => Call("card", x);
        Formula Subset(Formula x, Formula y) => Call("Subset", x, y);
        Formula Mem(Formula x, Formula y) => Call("Mem", x, y);
        var sets = Call("Finset", F.Id("V"));
        var body = declaration switch
        {
            "boundary_submodular" => All("A", sets, All("B", sets,
                Le(Add(Cardinality(Boundary(Intersection(a, b))),
                       Cardinality(Boundary(Call("Union", a, b)))),
                   Add(Cardinality(Boundary(a)), Cardinality(Boundary(b)))))),
            "boundary_separates" => All("A", sets, Implies(
                And(Nonempty(a), Nonempty(Opposite(a))), Call("Separates", g, Boundary(a)))),
            "exists_atom_of_vertexConnectivity_lt_degree" => All("d", F.Id("Nat"), Implies(
                And(All("v", F.Id("V"), Eq(Call("degree", g, v), d)),
                    And(Nonempty(F.Id("V")), Rel(k, FormulaRelationOperator.LessThan, d))),
                new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("A"), sets, Atom(a)))),
            "opposite_fragment" => All("A", sets, Implies(Fragment(a),
                And(Fragment(Opposite(a)), Eq(Boundary(Opposite(a)), Boundary(a))))),
            "subset_of_inter_nonempty" => All("A", sets, All("F", sets, Implies(
                And(Atom(a), And(Fragment(f), Nonempty(Intersection(a, f)))), Subset(a, f)))),
            "eq_of_inter_nonempty" => All("A", sets, All("B", sets, Implies(
                And(Atom(a), And(Atom(b), Nonempty(Intersection(a, b)))), Eq(a, b)))),
            "subset_boundary_of_mem" => All("A", sets, All("F", sets, All("v", F.Id("V"), Implies(
                And(Atom(a), And(Fragment(f), And(Mem(v, a), Mem(v, Boundary(f))))),
                Subset(a, Boundary(f)))))),
            "map" => All("A", sets, All("phi", Call("Aut", g), Implies(Atom(a),
                Atom(Call("image", aut, a))))),
            _ => throw new System.ArgumentException(declaration)
        };
        var carrier = F.Id("V");
        return All("V", F.Id("Type"), Implies(
            And(Call("Fintype", carrier), Call("DecidableEq", carrier)),
            All("G", Call("SimpleGraph", carrier),
                Implies(Call("DecidableAdjacency", g), body))));
    }


    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Rel(Formula l, FormulaRelationOperator op, Formula r) =>
        new Formula.Relation(l, op, r);
    private static Formula Eq(Formula l, Formula r) => Rel(l, FormulaRelationOperator.Equal, r);
    private static Formula Le(Formula l, Formula r) => Rel(l, FormulaRelationOperator.LessThanOrEqual, r);
    private static Formula Add(Formula l, Formula r) => Seq(l, Sp, Plus, Sp, r);
    private static Formula And(Formula l, Formula r) =>
        new Formula.Logic(l, FormulaLogicOperator.And, r);
    private static Formula Implies(Formula l, Formula r) =>
        new Formula.Logic(Seq(Open, l, Close), FormulaLogicOperator.Implies, Seq(Open, r, Close));
}
