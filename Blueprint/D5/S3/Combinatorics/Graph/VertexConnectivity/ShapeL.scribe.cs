using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.VertexConnectivity;

internal sealed class ShapeLDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeL.";
    private const string DegreeEightPrefix = "D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeEight.";
    private const string DegreeNinePrefix = "D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeNine.";
    private const string DegreeTenPrefix = "D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeTen.";
    private const string DegreeTwelvePrefix = "D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeTwelve.";
    private static readonly LibraryNoteRef Paper =
        LibraryNoteRef.Create("D5/L/GraphMetrics/basicpotocnik2026twoedgeorbits");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "At composite degree a finite connected regular graph of shape (L) exceeds the least-prime-divisor bound.",
        H("Vertex connectivity of shape (L)"),
        Blocks(
            Describe.Lean(DescribeId.Create("shape-l"), DeclarationHandle.Create(Prefix + "ShapeL"),
                H("Shape (L) under the full automorphism group"),
                StatementSource.FromAuthor(Disp(ShapePredicate())),
                AssessedProvenance.FromLiterature(Paper),
                Blocks(Paragraph(Text(
                    "A graph automorphism is an adjacency-preserving vertex permutation. "
                    + "The full group acts faithfully because each automorphism is determined by its "
                    + "vertex permutation. A subset U and its complement are the two vertex orbits. "
                    + "There is one nonempty orbit of unordered edges with both endpoints in U "
                    + "and one nonempty orbit of edges joining U to its complement."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("composite-degree-bound"),
                DeclarationHandle.Create(Prefix + "minFac_add_one_le_vertexConnectivity"),
                H("Nonattainment at composite degree"), StatementSource.FromAuthor(Disp(Bound())),
                AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text(
                        "Suppose a minimum separator has size at most the least prime factor of "
                        + "the composite degree. Each atom then has more than half the degree in "
                        + "vertices, and no atom fits inside a minimum separator. The atom "
                        + "intersection theorem implies that a vertex on an atom boundary belongs "
                        + "to no atom. Since every vertex is incident to a crossing edge and those "
                        + "edges form one orbit, no crossing edge can lie inside an atom. "
                        + "It follows that the atoms partition U and their boundaries lie in its complement.")),
                    Paragraph(Text(
                        "The proof of Theorem 2, Case I, in Bašić and Potočnik uses the equal "
                        + "sizes of the neighbor intersections at a boundary vertex. Here the "
                        + "number of such intersections is a divisor of the degree greater than one. "
                        + "Double counting at either end of the crossing edges shows that the "
                        + "number leaving an atom is at most the degree. The atom's size makes its "
                        + "common crossing degree one, so regularity forces the atom to be a clique "
                        + "of size equal to the degree.")),
                    Paragraph(Text(
                        "There are at least two boundary vertices, each with at least two "
                        + "neighbors in the clique. Since each clique vertex has a unique "
                        + "neighbor in the other orbit, some clique edges have endpoints with "
                        + "the same neighbor there and some have endpoints with different "
                        + "neighbors there. The full graph automorphism group preserves this "
                        + "property, contradicting transitivity on the internal edges."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("basic-potocnik-2026-shape-l-nonattainment"),
                    ResolutionKind.Proved,
                    [DeclarationHandle.Create(DegreeEightPrefix + "five_le_vertexConnectivity_of_degree_eight"),
                     DeclarationHandle.Create(DegreeEightPrefix + "exists_degree_eight_shapeL"),
                     DeclarationHandle.Create(DegreeNinePrefix + "five_le_vertexConnectivity_of_degree_nine"),
                     DeclarationHandle.Create(DegreeNinePrefix + "exists_degree_nine_shapeL"),
                     DeclarationHandle.Create(DegreeTenPrefix + "six_le_vertexConnectivity_of_degree_ten"),
                     DeclarationHandle.Create(DegreeTenPrefix + "exists_degree_ten_shapeL"),
                     DeclarationHandle.Create(DegreeTwelvePrefix + "six_le_vertexConnectivity_of_degree_twelve"),
                     DeclarationHandle.Create(DegreeTwelvePrefix + "exists_degree_twelve_shapeL")])),
            Describe.Lean(DescribeId.Create("degree-four-sharpness"),
                DeclarationHandle.Create(Prefix + "exists_degree_four_shapeL"),
                H("Sharpness at degree four"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Paper),
                Blocks(Paragraph(Text(
                "On a seven-vertex carrier there exist a simple graph with decidable adjacency "
                + "and a subset giving shape (L). The graph is connected, has degree four at every "
                + "vertex and has vertex connectivity three. "
                + "Join a matching of two edges to an independent set of three vertices "
                + "with all twelve crossing edges. Each matching vertex has degree one plus three "
                + "and each independent-set vertex has degree four. The matching vertices are exactly "
                + "the vertices incident to an edge with at least two common neighbors. Indeed, "
                + "a matching edge has three common neighbors and a crossing edge has one. "
                + "This characterization makes the two parts invariant under the full group. "
                + "Matching symmetries and arbitrary permutations of the three vertices act "
                + "transitively on both parts, on the two matching edges and on the crossing edges. "
                + "Deleting the independent set leaves the two matching edges disconnected. "
                + "The composite-degree lower bound gives connectivity three."))),
                DescribeRole.Theorem),
            Paragraph(Text("At degree six the exact minimum is four, as shown in the companion chapter.")),
            Paragraph(
                Text("At degree nine the universal lower bound is five ("),
                Ref(DegreeNinePrefix + "five_le_vertexConnectivity_of_degree_nine"),
                Text("). Three copies of the line graph of K₆ attached to five hubs attain it on fifty vertices ("),
                Ref(DegreeNinePrefix + "exists_degree_nine_shapeL"), Text(").")),
            Paragraph(
                Text("For finite connected regular graphs of shape (L), the sharp lower bounds on vertex "
                    + "connectivity at degrees eight, ten and twelve are five, six and six, respectively ("),
                Ref(DegreeEightPrefix + "five_le_vertexConnectivity_of_degree_eight"), Text(", "),
                Ref(DegreeTenPrefix + "six_le_vertexConnectivity_of_degree_ten"), Text(", "),
                Ref(DegreeTwelvePrefix + "six_le_vertexConnectivity_of_degree_twelve"),
                Text("). At degree eight, join two disjoint four-vertex cliques to five independent vertices ("),
                Ref(DegreeEightPrefix + "exists_degree_eight_shapeL"),
                Text("). At degree ten, join two disjoint five-vertex cliques to six independent vertices ("),
                Ref(DegreeTenPrefix + "exists_degree_ten_shapeL"),
                Text("). At degree twelve, take two copies of the categorical product of a triangle and a "
                    + "six-vertex clique. Add two independent vertices per triangle coordinate, each adjacent "
                    + "to the six vertices of that coordinate in each copy ("),
                Ref(DegreeTwelvePrefix + "exists_degree_twelve_shapeL"),
                Text("). In each construction, deleting the independent set separates the two copies.")))));

    private static Formula ShapePredicate() => All("V", F.Id("Type"),
        All("G", Call("SimpleGraph", F.Id("V")),
            All("U", Call("Finset", F.Id("V")), F.Id("Prop"))));

    private static Formula Bound()
    {
        var v = F.Id("V");
        var g = F.Id("G");
        var u = F.Id("U");
        var d = F.Id("d");
        var degrees = All("v", v, new Formula.Relation(Call("degree", g, F.Id("v")),
            FormulaRelationOperator.Equal, d));
        var composite = And(Le(Num(2), d), Seq(Neg, Sp, Call("Prime", d)));
        var bound = Le(Seq(Call("minFac", d), Sp, Plus, Sp, Num(1)),
            Call("vertexConnectivity", g));
        var hypothesis = And(Call("DecidableAdjacency", g),
            And(composite, And(Call("Connected", g), And(degrees, Call("ShapeL", g, u)))));
        return All("V", F.Id("Type"), Implies(And(Call("Fintype", v), Call("DecidableEq", v)),
            All("G", Call("SimpleGraph", v), All("U", Call("Finset", v), All("d", F.Id("Nat"),
                Implies(hypothesis, bound))))));
    }

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Le(Formula l, Formula r) =>
        new Formula.Relation(l, FormulaRelationOperator.LessThanOrEqual, r);
    private static Formula And(Formula l, Formula r) =>
        new Formula.Logic(l, FormulaLogicOperator.And, r);
    private static Formula Implies(Formula l, Formula r) =>
        new Formula.Logic(Seq(Open, l, Close), FormulaLogicOperator.Implies, Seq(Open, r, Close));
}
