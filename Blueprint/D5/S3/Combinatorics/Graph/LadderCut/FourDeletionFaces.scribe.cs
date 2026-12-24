using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.LadderCut;

internal sealed class FourDeletionFacesDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/LadderCut/FourDeletionFaces.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rungs and blocked-boundary diagonals determine how triangles enter the four-deletion cut complex of either physical ladder seam for n ≥ 5.",
        H("Auxiliary edges and neighborhood completions"),
        Blocks(
            Node("aux-graph", "fourDeletionAuxGraph", "Auxiliary graph", DescribeRole.Definition,
                "In physical rail coordinates, the ladder's rail edges preserve the rail label across every interior column boundary. The seam from column n − 1 to column 0 preserves the label for the circular ladder (t = 0) and exchanges it for the Möbius ladder (t = 1). The auxiliary graph joins opposite rails within a column and uses the complementary rail matching across each boundary."),
            Node("aux-connected", "fourDeletionAuxGraph_connected", "The auxiliary graph is connected", DescribeRole.Theorem,
                "At each forward step the diagonal reaches the next column, and a rung allows either rail there."),
            Node("aux-triangle", "triangle_face_of_auxEdge", "Triangles containing an auxiliary edge", DescribeRole.Theorem,
                "Complete the triangle to a full deleted column and a disjoint blocked boundary. If the triangle contains a rung, choose a boundary through its third vertex away from the rung column. Otherwise complete the third vertex's column to a rung, unless it is already an endpoint column and the triangle contains that rung."),
            Node("completion", "triangle_neighborhood_completion", "Neighborhood completion of an auxiliary-edge-free face", DescribeRole.Theorem,
                "In a facet containing the triangle, every auxiliary edge meets the fourth vertex. The facet classification therefore gives two distinct blocked boundaries meeting at that vertex. The two other endpoints and the fourth vertex form the neighborhood of its surviving rung partner. Each of the other three triangles contains at least one of the two diagonals."))));

    private static DocumentBlock Node(string id, string declaration, string title, DescribeRole role, string text) =>
        Describe.Lean(DescribeId.Create("four-deletion-faces-" + id), DeclarationHandle.Create(Owner + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(text))), role);
}
