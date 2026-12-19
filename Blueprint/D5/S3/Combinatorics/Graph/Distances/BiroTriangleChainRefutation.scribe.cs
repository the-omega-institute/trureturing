using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances;

internal sealed class BiroTriangleChainRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Distances/BiroTriangleChainRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphMetrics/biro2026infinitemetric");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A connected locally finite infinite chain of triangles has no bad pair in every finite-start-set orientation but has infinite strong metric dimension.",
        H("A counterexample to Question 5.4 on strong metric dimension"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("biro-q54-claim"), DeclarationHandle.Create(Prefix + "claim"),
                H("Question 5.4"),
                StatementSource.FromAuthor(Disp(new Formula.Logic(
                    F.Id("claim"), FormulaLogicOperator.Iff, Parenthesized(ClaimBody())))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("Question 5.4 on page 10 of arXiv:2604.14405v2 asks whether the absence of a bad pair for every finite W implies finite strong metric dimension. Definition 5.1 specifies W as a subset of the vertices. Section 1.1 imposes connectedness and local finiteness; the latter is expressed by finiteness of each neighbor set. SimpleGraph represents simple undirected graphs and dist counts edges of shortest paths. Each connected locally finite graph is countable, so its vertices can be represented in Type up to relabeling.")),
                    Paragraph(Text("A geodesic ray is a sequence r indexed by the natural numbers such that for every i ≤ j the graph distance from r(i) to r(j) is j−i. The unit-distance condition supplies adjacency and positive distances between distinct indices imply injectivity. Adjacent vertices on such a ray are consecutive. Traverses(G,W,u,v) means that some such sequence begins in W and has u and v in consecutive positions in that order.")),
                    Paragraph(Text("An edge is passable from u to v if u and v are adjacent and it is false that some W-ray traverses v to u while none traverses u to v. This is exactly Definition 5.1, including edges traversed in neither direction or in both directions. An oriented path is a finite injective sequence with the prescribed endpoints whose consecutive edges are passable. NoBadPair means that for every unequal u and v, such a path exists in at least one direction. Every Finset W, including the empty set, is quantified.")),
                    Paragraph(Text("HasFiniteStrongDimension means that there is a Finset S of vertices such that each unequal u,v has a member s of S and a shortest path from u to s containing v or from v to s containing u. The formal predicate uses Mathlib walks with IsPath, length equal to dist, and membership in support. Connectedness ensures that the graph distance is the actual finite shortest-path length. Hence existence of S is equivalent to the finiteness of the minimum cardinality in Section 1.1."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("biro-q54-result"), DeclarationHandle.Create(Prefix + "result"),
                H("The chain of triangles"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The triangle chain has vertices the natural numbers, with x_i labelled 2i and y_i labelled 2i+1. Edges join successive labels and even labels that differ by two. Each neighbor set lies below its label plus two.")),
                    Paragraph(Text("For labels a < b the candidate metric is floor((b+1)/2)−floor(a/2), extended by symmetry and zero on the diagonal. It vanishes only on the diagonal, satisfies the triangle inequality and equals one on every edge. Toward any target at positive distance, step by two from an even label when this stays between the endpoints, or step by one. Each such step lowers the candidate distance by one. The frozen WellCoveredPowerCliqueProduct.distance_certificate then supplies connectedness and identifies the candidate metric with graph distance.")),
                    Paragraph(Text("A geodesic ray reaches arbitrarily large labels arbitrarily late, since its distance from the start grows with the index. If a step decreased the label, its distance to a sufficiently large later vertex could not drop by one, by the exact formula. The ordinary spanning ray 0, 1, 2, … has even-to-even shortcuts. Each finite increasing interval is passable in every mixed orientation and supplies a path between its endpoints.")),
                    Paragraph(Text("For any finite resolving candidate S take n at least every label in S. Vertices 2n+1 and 2n+2 are distinct and have identical distances to every s in S by the distance formula. A shortest path containing the other vertex would force unequal distances, since the subpath between the distinct vertices has positive length. No finite S is a strong resolving set."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("biro-boone-novick-torek-2026-question-5-4"),
                    ResolutionKind.Refuted))),
        []));

    private static Formula ClaimBody()
    {
        var v = F.Id("V");
        var g = F.Id("G");
        var w = F.Id("W");
        var neighborFinite = All("v", v, Call("Finite", Call("neighborSet", g, F.Id("v"))));
        var noBadPairs = All("W", Call("Finset", v), Call("NoBadPair", g, w));
        return All("V", F.Id("Type"),
            All("G", Call("SimpleGraph", v),
                Implies(Call("Connected", g),
                    Implies(neighborFinite,
                        Implies(noBadPairs, Call("HasFiniteStrongDimension", g))))));
    }

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);

    private static Formula Implies(Formula premise, Formula conclusion) =>
        new Formula.Logic(Parenthesized(premise), FormulaLogicOperator.Implies, conclusion);

    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
}
