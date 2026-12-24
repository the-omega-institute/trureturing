using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.VertexConnectivity;

internal sealed class ShapeLDegreeTenDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeTen.";
    private static readonly LibraryNoteRef Paper =
        LibraryNoteRef.Create("D5/L/GraphMetrics/basicpotocnik2026twoedgeorbits");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The minimum vertex connectivity of a finite connected 10-regular graph of shape (L) is six.",
        H("Vertex connectivity in shape (L) at degree ten"),
        Blocks(
            Describe.Lean(DescribeId.Create("degree-ten-bound"),
                DeclarationHandle.Create(Prefix + "six_le_vertexConnectivity_of_degree_ten"),
                H("At least six vertices are needed"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text(
                        "Every finite connected simple 10-regular graph of shape (L) under the full "
                        + "automorphism group has vertex connectivity at least six. This is the lower "
                        + "bound in the degree-ten specialization of the question in §6.")),
                    Paragraph(Text(
                        "The composite-degree bound gives connectivity at least three. Suppose the "
                        + "connectivity κ is at most five, and choose a smallest fragment A for a "
                        + "minimum separator. Write a for its size, r for the crossing degree, and "
                        + "t for the number of neighbors in A of each boundary vertex. Each boundary "
                        + "vertex meets k atoms, with k at least two. The atom counts give ar = κt "
                        + "and 10 = kt. Together with a ≥ 11 − κ and a ≥ 11 − r, these leave "
                        + "(κ, a, r, t) equal to (3, 15, 1, 5), (4, 20, 1, 5), (4, 10, 2, 5), "
                        + "(5, 10, 1, 2), or (5, 25, 1, 5).")),
                    Paragraph(Text(
                        "In the cases with a = 15 or a = 25, the induced graph has odd internal "
                        + "degree nine at every vertex. Handshaking forces an even number of vertices "
                        + "of odd degree. When a = 10 and r = 1, the atom is a clique and the common "
                        + "crossing label obstruction applies. When a = 10 and r = 2, the degree-eight "
                        + "pair-label argument applies with internal degree eight. Each of the two "
                        + "boundary labels at a vertex contributes four intersections with the "
                        + "labels of other vertices. If c is the common intersection size on "
                        + "internal edges and m is the intersection size at the unique distinct "
                        + "nonneighbor, then 8 = 8c + m with m ≤ 2. Thus c = 1 and m = 0, forcing "
                        + "ten distinct pairs from a boundary of four vertices.")),
                    Paragraph(Text(
                        "In the twenty-vertex case the unique crossing neighbors label four parts "
                        + "of size five. Odd internal degree gives arc transitivity on the atom. "
                        + "At each vertex at least one of its nine internal neighbors has a different "
                        + "label, since a part has only five vertices. Its stabilizer is transitive "
                        + "on the nine neighbors and preserves label equality. Therefore the "
                        + "neighbors have at most three distinct labels with equal fiber sizes "
                        + "at most five. They split into three fibers of size three. Between any "
                        + "two parts the relation is cubic, and a left vertex stabilizer preserving "
                        + "both parts is transitive on its three right neighbors.")),
                    Paragraph(Text(
                        "The complement relation has degree two on each side. Fix a left vertex x "
                        + "with two right complement neighbors. If their other left complement "
                        + "neighbors are distinct, those two left vertices each have exactly one "
                        + "complement edge to the three actual neighbors of x. The two incidences "
                        + "are preserved by the stabilizer of x that preserves the parts. "
                        + "Transitivity requires the same count at the three actual neighbors, "
                        + "so the total cannot be two. Hence the two right complement neighbors "
                        + "have a common other left complement neighbor. Every class of left "
                        + "vertices with identical complement neighborhoods has size two, "
                        + "contradicting the odd left part size."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("degree-ten-sharpness"),
                DeclarationHandle.Create(Prefix + "exists_degree_ten_shapeL"),
                H("A graph attaining six"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text(
                        "Join two disjoint copies of K₅ to six independent vertices. The graph "
                        + "has sixteen vertices and degree ten. The clique vertices are precisely "
                        + "the vertices incident to an edge with nine common neighbors. A crossing "
                        + "edge has four common neighbors. This characterizes the vertex parts "
                        + "under every automorphism of the graph. Permutations of the two cliques, "
                        + "their vertex labels, and the independent vertices realize the required "
                        + "vertex and edge orbits. Deleting the six independent vertices separates "
                        + "the cliques. The universal lower bound gives connectivity six."))),
                DescribeRole.Theorem))));
}
