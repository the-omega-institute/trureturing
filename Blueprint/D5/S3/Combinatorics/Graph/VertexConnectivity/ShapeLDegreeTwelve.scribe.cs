using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.VertexConnectivity;

internal sealed class ShapeLDegreeTwelveDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeTwelve.";
    private static readonly LibraryNoteRef Paper =
        LibraryNoteRef.Create("D5/L/GraphMetrics/basicpotocnik2026twoedgeorbits");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The minimum vertex connectivity of a finite connected simple 12-regular graph of shape (L) is six.",
        H("Vertex connectivity in shape (L) at degree twelve"),
        Blocks(
            Describe.Lean(DescribeId.Create("degree-twelve-bound"),
                DeclarationHandle.Create(Prefix + "six_le_vertexConnectivity_of_degree_twelve"),
                H("The lower bound of six"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text(
                        "Every finite connected simple 12-regular graph of shape (L) under the full "
                        + "automorphism group has vertex connectivity at least six.")),
                    Paragraph(Text(
                        "The composite-degree bound gives κ ≥ 3. Suppose κ ≤ 5 and take a minimum-cut "
                        + "atom of size a. Write r for the number of boundary neighbors of each atom vertex "
                        + "and t for the number of neighbors in the atom of each boundary vertex. "
                        + "Counting gives ar = κt and 12 = kt with k ≥ 2. The bounds a ≥ 13 − κ "
                        + "and a ≥ 13 − r leave r = 1 or one of the three cases "
                        + "(κ, a, r, t) = (4, 12, 2, 6), (5, 15, 2, 6), and (5, 10, 3, 6).")),
                    Paragraph(Text(
                        "When r = 1, label each atom vertex by its unique boundary neighbor. "
                        + "Each label occurs at most six times because 12 = kt and k ≥ 2. "
                        + "Among its eleven internal neighbors, every vertex therefore has one "
                        + "outside its own label class. If an internal edge cannot be "
                        + "reversed, its directed orbit orients all internal edges. The atom stabilizer "
                        + "is vertex transitive, so double counting makes the constant in-degree and "
                        + "out-degree equal, contradicting odd degree. Directed-edge transitivity "
                        + "makes the stabilizer of a vertex transitive on its internal neighbors. "
                        + "The stabilizer fixes the vertex's own label and permutes the other labels. "
                        + "All eleven neighbors thus lie in at most four equal nonempty label "
                        + "fibers of size at most six, contradicting primality of eleven.")),
                    Paragraph(Text(
                        "For r > 1, label each atom vertex by its set of boundary neighbors. "
                        + "Summing intersections with its label over the other vertices gives r(t − 1). "
                        + "In the pair case this equals ten. There are ten internal neighbors with a "
                        + "common edge intersection size c and at most four distinct nonneighbors, "
                        + "each contributing at most two. Thus c = 1 and the nonneighbors contribute zero. "
                        + "The labels are distinct, but four or five boundary vertices give too few pairs. "
                        + "In the triple case the atom is a clique on ten vertices, and 9c = 15 "
                        + "has no integer solution."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("degree-twelve-sharpness"),
                DeclarationHandle.Create(Prefix + "exists_degree_twelve_shapeL"),
                H("A graph attaining six"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text(
                        "There exists a connected simple 12-regular graph with decidable adjacency "
                        + "on forty-two vertices, a subset giving shape (L), and vertex connectivity six.")),
                    Paragraph(Text(
                        "Use two copies of the categorical product of a triangle and a six-vertex "
                        + "clique. Within either copy, vertices are adjacent if both coordinates differ. "
                        + "Add six independent vertices indexed by a triangle coordinate and a bit. "
                        + "Each is adjacent to the six vertices of its coordinate in each copy. "
                        + "A product vertex has ten internal and two crossing neighbors. "
                        + "Each independent vertex has twelve neighbors.")),
                    Paragraph(Text(
                        "Internal edges have four common neighbors and crossing edges have zero. "
                        + "The full automorphism group therefore preserves the product vertices, "
                        + "which are exactly the vertices incident to edges with four common neighbors. "
                        + "Apply the same triangle-label permutation simultaneously in both product "
                        + "copies and on the independent vertices. The copies, the six-clique labels "
                        + "in both copies together, and the bit labels can also be permuted. "
                        + "These symmetries act transitively on each vertex orbit and each unordered edge orbit. "
                        + "Deleting the six independent vertices separates the copies. "
                        + "The universal lower bound gives equality.")),
                    Paragraph(Text(
                        "This graph occurs in Nino Bašić's census of graphs with at most four edge "
                        + "orbits as row 5772 of two_n42.g6 in the two-edge-orbits archive."))),
                DescribeRole.Theorem))));
}
