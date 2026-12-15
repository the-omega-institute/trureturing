using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.VertexConnectivity;

internal sealed class ShapeLEvenDegreeDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLEvenDegree.";
    private const string DegreeTwelvePrefix = "D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeTwelve.";
    private static readonly LibraryNoteRef Paper =
        LibraryNoteRef.Create("D5/L/GraphMetrics/basicpotocnik2026twoedgeorbits");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The minimum vertex connectivity is six at degrees d ≥ 12 with d ≡ 0 or 2 modulo six.",
        H("Vertex connectivity in shape (L) at even degree"),
        Blocks(
            Describe.Lean(DescribeId.Create("even-degree-bound"),
                DeclarationHandle.Create(Prefix + "six_le_vertexConnectivity_of_even_degree"),
                H("The uniform lower bound of six"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text(
                        "Let d ≥ 12 be congruent to zero or two modulo six. Either residue makes d even. "
                        + "Every finite connected simple d-regular graph of shape (L) under "
                        + "the full automorphism group has vertex connectivity at least six.")),
                    Paragraph(
                        Ref(DegreeTwelvePrefix + "six_le_vertexConnectivity_of_degree_twelve"),
                        Text(" supplies the base case. For d = 2s with s ≥ 7, "
                        + "suppose the connectivity κ is at most five and take a minimum-cut atom of size a. "
                        + "Let r be the crossing degree of an atom vertex and let t be the number of "
                        + "atom neighbors of a boundary vertex. Then ar = κt, 2s = kt with k ≥ 2, "
                        + "and a ≥ 2s + 1 − κ and a ≥ 2s + 1 − r. These imply r ≤ 2.")),
                    Paragraph(Text(
                        "For r = 1, each atom vertex has a unique boundary label. Its odd internal degree "
                        + "2s − 1 gives transitivity on directed internal edges. A vertex stabilizer acts "
                        + "transitively on its internal neighbors and fixes its own label. Since each "
                        + "label appears at most t ≤ s times, these neighbors lie in at least two and at most "
                        + "four equal nonempty fibers of other labels. Their number divides 2s − 1, so it "
                        + "equals three. This contradicts the residue of d modulo six.")),
                    Paragraph(Text(
                        "For r = 2, the bounds force k = 2 and t = s. Summing intersections with a "
                        + "fixed vertex's pair of labels over all other atom vertices gives 2s − 2. "
                        + "The common intersection size on internal edges cannot be zero. Otherwise the "
                        + "2s − 2 internal neighbors avoid the s vertices with one fixed label, "
                        + "although a ≤ 5s/2. The common size is therefore one and every distinct "
                        + "nonneighbor contributes zero. All atom vertices would have distinct label pairs, "
                        + "while the boundary supplies at most ten pairs and a ≥ 2s − 1."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("even-degree-sharpness"),
                DeclarationHandle.Create(Prefix + "exists_even_degree_shapeL"),
                H("A graph attaining six at each degree"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text(
                        "For every d ≥ 12 congruent to zero or two modulo six, "
                        + "a finite connected simple d-regular graph of shape (L) attains vertex connectivity six.")),
                    Paragraph(Text(
                        "Put s = d/2. Take two copies of the categorical product of a triangle "
                        + "and an s-vertex clique. Within each copy, join two vertices when both coordinates differ. "
                        + "Add six independent vertices indexed by a triangle coordinate and a bit. "
                        + "Each is adjacent to the entire fiber of its triangle coordinate in both copies. "
                        + "The degree at a product vertex is 2(s − 1) + 2, while each independent vertex "
                        + "has degree 2s.")),
                    Paragraph(Text(
                        "An internal edge has s − 2 common neighbors, and a crossing edge has zero. "
                        + "The product vertices are exactly the vertices incident to edges with s − 2 common "
                        + "neighbors, so the full automorphism group preserves them. Permutations of the copies, "
                        + "triangle coordinates, clique coordinates and bit labels act transitively within "
                        + "each vertex part and each edge type. Deleting the six independent vertices "
                        + "separates the copies, and the universal lower bound gives equality."))),
                DescribeRole.Theorem))));
}
