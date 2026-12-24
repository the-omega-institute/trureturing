using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.VertexConnectivity;

internal sealed class ShapeLDegreeSixDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeSix.";
    private static readonly LibraryNoteRef Paper =
        LibraryNoteRef.Create("D5/L/GraphMetrics/basicpotocnik2026twoedgeorbits");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The minimum vertex connectivity of a finite connected 6-regular graph of shape (L) is four.",
        H("Vertex connectivity in shape (L) at degree six"),
        Blocks(
            Describe.Lean(DescribeId.Create("degree-six-bound"),
                DeclarationHandle.Create(Prefix + "four_le_vertexConnectivity_of_degree_six"),
                H("At least four vertices are needed"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text(
                        "Every finite connected simple 6-regular graph of shape (L) under the full "
                        + "automorphism group has vertex connectivity at least four. The "
                        + "composite-degree bound first gives connectivity at least three.")),
                    Paragraph(Text(
                        "If the connectivity were three, let A be a smallest fragment of a "
                        + "minimum separator. Every vertex of A has the same positive number r "
                        + "of crossing neighbors. Each boundary vertex has t neighbors in A and "
                        + "meets k smallest fragments in fibers of size t, with k at least two. "
                        + "Counting gives |A| r = 3t and 6 = kt. All neighbors of a vertex of A "
                        + "are in A or on its boundary, so |A| is at least four. Its internal "
                        + "degree is 6 − r, so |A| is also at least 7 − r. These bounds force "
                        + "r = 1 and t equal to two or three.")),
                    Paragraph(Text(
                        "For t = 2 the fragment is a clique on six vertices. Two endpoints "
                        + "of a clique edge can share their unique crossing neighbor or have "
                        + "different crossing neighbors. These two possibilities are invariant "
                        + "under automorphisms and contradict internal-edge transitivity. "
                        + "For t = 3 the induced graph on the fragment has nine vertices "
                        + "of degree five. The handshaking lemma rules out an odd number "
                        + "of odd-degree vertices."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("degree-six-sharpness"),
                DeclarationHandle.Create(Prefix + "exists_degree_six_shapeL"),
                H("A graph attaining four"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text(
                        "There exists a simple graph with decidable adjacency on ten vertices, "
                        + "together with a subset giving shape (L). The graph is connected, "
                        + "every vertex has degree six, and its vertex connectivity is four.")),
                    Paragraph(Text(
                        "Join two disjoint triangles to an independent set of four vertices. "
                        + "Each triangle vertex has two neighbors in its triangle and four across "
                        + "the join. Each independent vertex has six neighbors across the join. "
                        + "The triangle vertices are precisely the vertices incident to an edge "
                        + "with five common neighbors. Crossing edges have two common neighbors. "
                        + "This intrinsic characterization forces every automorphism to preserve "
                        + "the two parts. The triangle and independent-set permutations act "
                        + "transitively on each part, on the triangle edges and on the crossing edges. "
                        + "Deleting the four independent vertices separates the triangles. "
                        + "The universal lower bound gives equality."))),
                DescribeRole.Theorem))));
}
