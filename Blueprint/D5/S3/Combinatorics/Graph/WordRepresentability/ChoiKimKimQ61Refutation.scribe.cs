using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.WordRepresentability;

internal sealed class ChoiKimKimQ61RefutationDocument : IScribeDocumentDefinition
{
    private const string Owner =
        "D5/S3/Combinatorics/Graph/WordRepresentability/ChoiKimKimQ61Refutation.";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/DirectedGraphs/choikimkim2019operations");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A 27-vertex categorical product of triangles refutes safe edge contraction.",
        H("A graph with no semi-transitively orientable edge contraction"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("choi-kim-kim-safe-edge-claim"),
                DeclarationHandle.Create(Owner + "claim"),
                H("Question 6.1 on safe edge contraction"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "Question 6.1 in §6 on page 14 of arXiv:1810.11620v1 asks whether "
                        + "a non-empty semi-transitively orientable graph has an edge whose contraction "
                        + "is semi-transitively orientable. The claim quantifies over finite simple "
                        + "graphs with at least one edge. It allows any fresh orientation of the "
                        + "contracted graph. Simple contraction merges adjacent endpoints, removes "
                        + "loops, and coalesces duplicate edges.")),
                    Paragraph(Text(
                        "An orientation chooses exactly one direction per edge. It is semi-transitive "
                        + "when it is acyclic and each directed path on at least four distinct vertices "
                        + "with a forward arc from its first to its last vertex has every forward arc "
                        + "between its vertices. In an acyclic orientation, any edge between vertices "
                        + "on such a path must point forward, so this is the source's absence of "
                        + "non-transitive induced shortcuts. The source imposes no in-degree bound. "
                        + "The exact wording and numbering are verified for arXiv v1. The full "
                        + "journal text requires subscription access."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("choi-kim-kim-safe-edge-refuted"),
                DeclarationHandle.Create(Owner + "result"),
                H("Every edge contraction of the categorical cube fails"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Take the categorical product of three triangles, with 27 vertices "
                        + "in {0,1,2}³ and adjacency when all three coordinates differ. Orient each "
                        + "edge by increasing first coordinate. This is acyclic, and every directed "
                        + "path has at most three vertices. In each coordinate an independent "
                        + "permutation sends 0 and 1 to the corresponding distinct endpoint "
                        + "coordinates of any ordered edge and preserves adjacency.")),
                    Paragraph(Text(
                        "After contracting 000 and 111, the merged vertex is adjacent to "
                        + "each of 200, 022, 211, 002 and 121. Those vertices induce a chordless "
                        + "cycle in the listed order, so the six vertices induce the wheel W₅. "
                        + "The coordinate permutations transport this induced wheel to every "
                        + "ordered edge contraction.")),
                    Paragraph(Text(
                        "The proof encodes the ten wheel edges by ten bits and checks all "
                        + "1,024 orientations by kernel reduction. Each contains a directed triangle, "
                        + "a directed five-cycle on the rim, or a directed path on four distinct "
                        + "vertices with a forward closing arc and a missing diagonal. Pulling back "
                        + "any proposed semi-transitive orientation along the induced wheel inclusion "
                        + "preserves acyclicity and path completion. The wheel obstruction gives "
                        + "a contradiction for every edge.")),
                    Paragraph(Text(
                        "Theorems 1.1 and 1.2 of the source give the neighborhood comparability "
                        + "condition and the wheel obstruction, and Proposition 1.5 gives heredity "
                        + "under vertex deletion. These published results also explain the obstruction. "
                        + "No answer to Question 6.1 was located in the preregistered literature "
                        + "search. The full journal wording and absolute publication priority "
                        + "remain unverified."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("choi-kim-kim-2018-safe-edge-contraction"),
                    ResolutionKind.Refuted))),
        []));
}
