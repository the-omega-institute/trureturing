using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances;

internal sealed class AlikhaniSoltaniSquareAutomorphismRefutationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Distances/AlikhaniSoltaniSquareAutomorphismRefutation.";
    private static readonly LibraryNoteRef Paper =
        LibraryNoteRef.Create("D5/L/GraphMetrics/alikhanisoltani2016distinguishing");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A six-cycle with one leaf refutes both clauses of Conjecture 2.17 about automorphisms of graph squares.",
        H("Automorphisms of a six-cycle with a leaf and of its square"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("alikhani-soltani-conjecture-2-17"),
                DeclarationHandle.Create(Owner + "claim"),
                H("The two implications in Conjecture 2.17"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Paper),
                Blocks(
                    Paragraph(Text("Clause (i) asserts equality of automorphisms for a connected finite graph when its radius r and diameter d satisfy r < d ≤ 2r − 2. Clause (ii) asserts the same equality for a connected finite bipartite graph with radius greater than two.")),
                    Paragraph(Text("The square has the original vertices and joins distinct vertices whose shortest-path distance is at most two. Automorphisms of either graph are viewed as permutations of that common vertex set."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("alikhani-soltani-both-clauses-refuted"),
                DeclarationHandle.Create(Owner + "result"),
                H("One witness refutes both clauses"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text("Take the cycle 0–1–2–3–4–5–0 and attach leaf 6 at 0. The two sides are {0,2,4} and {1,3,5,6}. For each target vertex the certified distance label can decrease by at most one along an edge, and every other vertex has an adjacent vertex whose label is one less. This bounds the length of every Mathlib walk from below and constructs one of the stated length. The eccentricities in vertex order are 3, 3, 3, 4, 3, 3, 4, giving radius 3 and diameter 4.")),
                    Paragraph(Text("On the first six vertices, the square omits exactly the three opposite pairs 03, 14, and 25. The permutation (0 1)(3 4) preserves those pairs as a set and preserves the square neighbors {0,1,5} of vertex 6. The same permutation sends the original edge 06 to the nonedge 16. The two independent negations use 3 < 4 ≤ 2·3 − 2 for clause (i) and the bipartition with 3 > 2 for clause (ii)."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("alikhani-soltani-2016-square-automorphisms"),
                    ResolutionKind.Refuted))), []));
}
