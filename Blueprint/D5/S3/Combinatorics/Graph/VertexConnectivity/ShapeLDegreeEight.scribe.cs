using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.VertexConnectivity;

internal sealed class ShapeLDegreeEightDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeEight.";
    private static readonly LibraryNoteRef Paper =
        LibraryNoteRef.Create("D5/L/GraphMetrics/basicpotocnik2026twoedgeorbits");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The minimum vertex connectivity of a finite connected 8-regular graph of shape (L) is five.",
        H("Vertex connectivity in shape (L) at degree eight"),
        Blocks(
            Describe.Lean(DescribeId.Create("degree-eight-bound"),
                DeclarationHandle.Create(Prefix + "five_le_vertexConnectivity_of_degree_eight"),
                H("At least five vertices are needed"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text(
                        "Every finite connected simple 8-regular graph of shape (L) under the full "
                        + "automorphism group has vertex connectivity at least five. The "
                        + "composite-degree bound gives connectivity at least three.")),
                    Paragraph(Text(
                        "Suppose the connectivity κ is three or four. An atom A is a smallest fragment "
                        + "for a minimum separator. Each vertex of A has r crossing neighbors. "
                        + "A boundary vertex has t neighbors in A and meets k atoms in fibers of size t, "
                        + "where k is at least two. For the atom size a, counting gives ar = κt and 8 = kt. "
                        + "The bounds a ≥ 9 − κ and a ≥ 9 − r leave (κ, a, r, t) equal to "
                        + "(3, 12, 1, 4), (4, 8, 1, 2), (4, 16, 1, 4), or (4, 8, 2, 4).")),
                    Paragraph(Text(
                        "With a = 8 and r = 1 the atom is a clique. Whether the endpoints of an internal "
                        + "edge share their unique crossing neighbor is invariant under automorphisms. "
                        + "Both possibilities occur in the clique, contradicting internal-edge transitivity.")),
                    Paragraph(Text(
                        "In the other cases with r = 1, label each atom vertex by its unique crossing "
                        + "neighbor. Its seven internal neighbors cannot all share its label because "
                        + "each boundary vertex has four neighbors in the atom. Internal-edge transitivity "
                        + "therefore forces different labels on every internal edge. If an edge cannot "
                        + "be reversed by an automorphism, the orbit of its directed version orients "
                        + "the internal edges. Automorphisms stabilizing the atom act transitively on "
                        + "its vertices. Counting directed edges by their two endpoints then makes "
                        + "the constant in-degree and out-degree equal, contradicting degree seven. "
                        + "Directed-edge transitivity makes the nonempty label fibers in an internal "
                        + "neighborhood equal in size. Seven neighbors cannot be partitioned into "
                        + "at most three equal nonempty fibers of size at most four.")),
                    Paragraph(Text(
                        "With a = 8 and r = 2, each atom vertex has six internal neighbors and one "
                        + "distinct nonneighbor. Label each vertex by its two boundary neighbors. "
                        + "For a fixed vertex, each of its two labels occurs at three other atom vertices. "
                        + "The sum of label intersection sizes over all other vertices is therefore six. "
                        + "Edge transitivity gives a constant intersection size c on internal edges, "
                        + "so 6 = 6c + m, where m ≤ 2 is the intersection size at the unique nonneighbor. "
                        + "Thus c = 1 and m = 0. All eight labels are distinct, but a four-element "
                        + "boundary has only six two-element subsets."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("internal-degree-by-crossing-count"),
                DeclarationHandle.Create(Prefix + "atom_internal_degree_of_crossing"),
                H("Internal degree from the crossing degree"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Paper),
                Blocks(Paragraph(Text(
                    "When the atom is contained in the internal vertex orbit and its boundary "
                    + "lies outside that orbit, the neighbors of an atom vertex split into "
                    + "internal and crossing neighbors. With regular degree d and crossing "
                    + "degree r, the internal degree is d − r."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("odd-internal-degree-arc-transitivity"),
                DeclarationHandle.Create(Prefix + "atom_internal_arc_trans_of_odd"),
                H("Odd internal degree forces arc transitivity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Paper),
                Blocks(Paragraph(Text(
                    "Suppose the atom lies in the internal vertex orbit and has constant odd "
                    + "internal degree. If no graph automorphism reverses an internal edge, "
                    + "the orbit of a directed edge orients every internal edge. Vertex "
                    + "transitivity on the atom then gives constant in-degree and out-degree. "
                    + "Counting the arcs at each endpoint makes these degrees equal, which "
                    + "contradicts odd internal degree."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("two-label-obstruction-by-counts"),
                DeclarationHandle.Create(Prefix + "atom_two_label_obstruction_of_counts"),
                H("An obstruction from pairs of boundary labels"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Paper),
                Blocks(Paragraph(Text(
                    "Suppose a vertex set within the internal orbit has n + 2 vertices, "
                    + "internal degree n > 2, two crossing labels per vertex, and t neighbors "
                    + "in the set at every boundary vertex. If 2(t − 1) = n, counting the "
                    + "label intersections at any vertex gives n = nc + m, where c is the "
                    + "internal edge intersection size and m ≤ 2 is the intersection size "
                    + "at the unique distinct nonneighbor. The resulting c = 1 and m = 0 "
                    + "make the labels distinct. This is impossible when there are fewer "
                    + "boundary pairs than vertices in the set."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("degree-eight-sharpness"),
                DeclarationHandle.Create(Prefix + "exists_degree_eight_shapeL"),
                H("A graph attaining five"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text(
                        "There exists a connected simple 8-regular graph with decidable adjacency "
                        + "on thirteen vertices, a subset giving shape (L), and vertex connectivity five.")),
                    Paragraph(Text(
                        "Join two disjoint four-vertex cliques to a five-vertex independent set. "
                        + "Clique vertices have three neighbors in their clique and five across the join. "
                        + "Independent vertices have eight neighbors across the join. Clique vertices "
                        + "are precisely those incident to an edge with seven common neighbors. Crossing "
                        + "edges have three common neighbors. This characterization forces every "
                        + "automorphism to preserve the clique and independent vertex sets. Permutations "
                        + "of the cliques, their vertices, and the independent vertices realize the "
                        + "required vertex and edge orbits. Deleting the five independent vertices "
                        + "separates the cliques, and the universal lower bound gives equality."))),
                DescribeRole.Theorem))));
}
