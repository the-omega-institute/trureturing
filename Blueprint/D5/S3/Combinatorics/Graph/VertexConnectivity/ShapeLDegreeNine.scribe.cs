using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.VertexConnectivity;

internal sealed class ShapeLDegreeNineDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeNine.";
    private static readonly LibraryNoteRef Paper =
        LibraryNoteRef.Create("D5/L/GraphMetrics/basicpotocnik2026twoedgeorbits");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The minimum vertex connectivity of a finite connected simple 9-regular graph of shape (L) is five.",
        H("Vertex connectivity in shape (L) at degree nine"),
        Blocks(
            Paragraph(Text(
                "Nino Bašić and Primož Potočnik ask in §6 of Connectivity of graphs with two edge orbits "
                + "how small the vertex connectivity of a d-valent graph of shape (L) can be. "
                + "This chapter settles the degree-nine case. "
                + "https://arxiv.org/html/2612.18646v1#S6.p2.1")),
            Describe.Lean(DescribeId.Create("degree-nine-bound"),
                DeclarationHandle.Create(Prefix + "five_le_vertexConnectivity_of_degree_nine"),
                H("The lower bound of five"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text(
                        "Every finite connected simple 9-regular graph of shape (L) for its full "
                        + "automorphism group has vertex connectivity at least five, at arbitrary finite order.")),
                    Paragraph(Text(
                        "The composite-degree bound gives connectivity at least four. Suppose equality "
                        + "holds and take an atom A of size a with a four-vertex boundary. If each "
                        + "atom vertex has r crossing neighbors and each boundary vertex has t neighbors "
                        + "in the atom, the crossing counts give ar = 4t and 9 = kt with k at least two. "
                        + "The degree bound gives a at least six, so t = 3 and ar = 12. "
                        + "A crossing degree r of at least two would force r = 2 and a = 6, leaving "
                        + "too few neighbors for degree nine. Hence r = 1 and a = 12.")),
                    Paragraph(Text(
                        "Label each atom vertex by its unique crossing neighbor. There are four label "
                        + "classes of size three. Some internal edge joins distinct labels because each "
                        + "vertex has eight internal neighbors. Internal edge transitivity then forces "
                        + "every internal edge to join distinct labels. Each vertex has exactly one "
                        + "nonneighbor among the nine vertices of the other labels.")),
                    Paragraph(Text(
                        "Direct an edge from a vertex toward each of its two neighbors with the "
                        + "same label as that unique nonneighbor. The relation is invariant under "
                        + "automorphisms stabilizing the atom. An automorphism mapping an edge of the "
                        + "atom to another such edge stabilizes the atom, by atom disjointness. Thus "
                        + "every internal edge is covered in at least one direction. Each vertex has "
                        + "out-degree two and in-degree at least six in this relation, contradicting "
                        + "equality of the total in-degree and out-degree."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("degree-nine-sharpness"),
                DeclarationHandle.Create(Prefix + "exists_degree_nine_shapeL"),
                H("A graph attaining five on fifty vertices"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text(
                        "On a fifty-vertex carrier there exist a connected simple 9-regular graph "
                        + "with decidable adjacency and a subset giving shape (L) for the full "
                        + "automorphism group. The graph has vertex connectivity five.")),
                    Paragraph(Text(
                        "Take three disjoint copies of the line graph of K₆. Label each line-graph "
                        + "vertex by the factor containing its edge of K₆ in the cyclic one-factorization. "
                        + "Add five independent hubs, one for each label, and attach each line-graph "
                        + "vertex to its hub. A line-graph vertex has eight neighbors in its copy and "
                        + "one hub neighbor. Each hub has three neighbors in each copy. The copies "
                        + "are connected and each hub meets every copy, making the graph connected.")),
                    Paragraph(Text(
                        "A finite certificate checks that all ordered adjacent pairs within one copy "
                        + "are reached from a base pair by at most ten applications of two "
                        + "factorization-preserving permutations. Lean realizes these moves as graph "
                        + "automorphisms by acting on all copies and on the hub labels together. "
                        + "The proof consumes this certificate to establish transitivity on internal "
                        + "arcs and, together with copy permutations, on the two vertex parts and on "
                        + "crossing edges.")),
                    Paragraph(Text(
                        "Internal edges have four common neighbors and crossing edges have zero. "
                        + "The line-graph vertices are exactly the vertices incident to an edge with "
                        + "four common neighbors, so the full group preserves the two parts. "
                        + "The constructed automorphisms give the required transitivity on each "
                        + "part and each unordered edge orbit. Deleting the five hubs separates the "
                        + "copies, and the universal lower bound gives equality."))),
                DescribeRole.Theorem))));
}
