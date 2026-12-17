using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.VertexConnectivity;

internal sealed class ShapeLProductDocument : IScribeDocumentDefinition
{
    private const string Witness =
        "D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLProduct.exists_product_shapeL";
    private static readonly LibraryNoteRef Paper =
        LibraryNoteRef.Create("D5/L/GraphMetrics/basicpotocnik2026twoedgeorbits");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two copies of a triangle times a clique yield a regular graph of shape (L) with a six-vertex cut.",
        H("Product graphs of shape (L)"),
        Blocks(
            Describe.Lean(DescribeId.Create("product-witness"),
                DeclarationHandle.Create(Witness),
                H("The regular product witness"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text(
                        "For each integer s ≥ 3, there is a finite connected simple 2s-regular graph "
                        + "of shape (L) with vertex connectivity at most six.")),
                    Paragraph(Text(
                        "Take two copies of the categorical product of a triangle and an s-vertex clique. "
                        + "Within each copy, join two vertices when both coordinates differ. Add six "
                        + "independent vertices indexed by a triangle coordinate and a bit. Each joins "
                        + "its entire triangle-coordinate fiber in both copies. Product vertices have "
                        + "degree 2(s − 1) + 2, and each independent vertex has degree 2s.")),
                    Paragraph(Text(
                        "An internal edge has s − 2 common neighbors, and a crossing edge has zero. "
                        + "The product vertices are exactly the vertices incident to edges with s − 2 "
                        + "common neighbors, so the full automorphism group preserves them. Permutations "
                        + "of copies, triangle coordinates, clique coordinates and bit labels act "
                        + "transitively on each vertex part and each edge type. The shared boundary "
                        + "connects the copies, and deleting it separates them."))),
                DescribeRole.Theorem))));
}
