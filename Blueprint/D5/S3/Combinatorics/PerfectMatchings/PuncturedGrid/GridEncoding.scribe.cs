using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.PerfectMatchings.PuncturedGrid;

internal sealed class GridEncodingDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/GridEncoding.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/byungoddard2025onehole");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Perfect matchings of the punctured board correspond to supported bijections from black cells to live white "
        + "cells.",
        H("Board cells and primal and dual edge labels"),
        Blocks(
            Node("cell", "Board cells", "Cell",
                "For natural p and q, this type is Fin (2p + 1) times Fin (2q + 1), the zero-based positions of "
                + "the original board.",
                DescribeRole.Definition),
            Node("primal", "Primal vertices", "Primal",
                "The type Fin (p + 1) times Fin (q + 1) indexes the white board cells with two odd one-based "
                + "coordinates.",
                DescribeRole.Definition),
            Node("face-cell", "Bounded faces", "FaceCell",
                "The type Fin p times Fin q indexes the white board cells with two even one-based coordinates. "
                + "A face indexed by the zero-based pair (i, j) lies at the one-based board cell (2(i + 1), 2(j + "
                + "1)).",
                DescribeRole.Definition),
            Node("dual", "Dual vertices", "Dual",
                "An optional bounded face represents a vertex of the dual grid. A present index names a bounded "
                + "face, and none names the exterior face.",
                DescribeRole.Definition),
            Node("black", "Black labels", "Black",
                "Black labels are the disjoint sum of Fin (p + 1) times Fin q and Fin p times Fin (q + 1). The "
                + "first summand indexes horizontal primal edges and the second indexes vertical primal edges. "
                + "Each label also indexes the dual edge crossing that primal edge.",
                DescribeRole.Definition),
            Node("white", "Live white endpoints", "White",
                "For a deleted bounded face z, the live white types are the disjoint sum of all primal vertices "
                + "and the bounded faces other than z. These are the cells of Byun and Goddard's majority "
                + "checkerboard color that survive the deletion.",
                DescribeRole.Definition, AssessedProvenance.FromRepo(Source)),
            Node("face-cell-coordinates", "Board position of a face", "faceCell",
                "Send a bounded face with zero-based coordinates (i, j) to the board cell with zero-based "
                + "coordinates (2i + 1, 2j + 1).",
                DescribeRole.Definition),
            Node("black-coord", "Board position of a black label", "blackCoord",
                "Map a left-summand label (i, j) to the zero-based board coordinates (2i, 2j + 1), and a "
                + "right-summand label to (2i + 1, 2j).",
                DescribeRole.Definition),
            Node("live-cell", "Board cells outside the hole", "LiveCell",
                "For a given z, take the subtype of original board cells unequal to faceCell z.",
                DescribeRole.Definition),
            Node("face-at", "Dual face lookup", "faceAt",
                "For natural indices i and j and face dimensions p and q, return the bounded face (i, j) when i "
                + "is less than p and j is less than q. Return the exterior face otherwise.",
                DescribeRole.Definition),
            Node("primal-ends", "Primal endpoints of a label", "primalEnds",
                "A left-summand label (i, j) has ordered endpoints (i, j) and (i, j + 1). A right-summand label "
                + "has ordered endpoints (i, j) and (i + 1, j). All coordinates are zero-based primal indices.",
                DescribeRole.Definition),
            Node("dual-ends", "Dual endpoints of a label", "dualEnds",
                "Across a left-summand label (i, j), the ordered dual endpoints are the faces at (i − 1, j) and "
                + "(i, j). Across a right-summand label they are the faces at (i, j − 1) and (i, j). A position "
                + "outside the face rectangle denotes the exterior, including an index of minus one.",
                DescribeRole.Definition),
            Node("primal-ends-ne", "Distinct primal ends", "primalEnds_ne",
                "For every black label, the first and second primal endpoints are distinct.",
                DescribeRole.Theorem),
            Node("dual-ends-ne", "Distinct dual ends", "dualEnds_ne",
                "For a rectangle admitting a bounded face index z and every black label, the two dual endpoints "
                + "are distinct in the type that includes the exterior.",
                DescribeRole.Theorem),
            Node("adjacent", "Unit board adjacency", "Adjacent",
                "Two original board cells are adjacent if one coordinate agrees and the other differs by one.",
                DescribeRole.Definition),
            Node("tail-incident", "Incidence with a live white endpoint", "TailIncident",
                "For a fixed deleted face z and black label b, a live white endpoint is incident when it is "
                + "either primal endpoint of b on the primal side, or when its underlying bounded face is either "
                + "dual endpoint of b on the face side.",
                DescribeRole.Definition),
            Node("adjacent-iff-tail-incident", "Board adjacency is tail incidence", "adjacent_iff_tailIncident",
                "For every black label b and live white endpoint w at the given hole, the board position of b "
                + "is adjacent to the board position of w exactly when TailIncident b w holds.",
                DescribeRole.Theorem),
            Node("board-graph", "Punctured board graph", "boardGraph",
                "The simple graph on LiveCell z joins precisely the cells whose original board positions "
                + "satisfy Adjacent.",
                DescribeRole.Definition),
            Node("tail-assignment", "Supported tail assignments", "TailAssignment",
                "For a fixed hole z, a tail assignment is a bijection from Black p q to White p q z that sends "
                + "each black label to an incident live white endpoint.",
                DescribeRole.Definition),
            Node("board-matching-equiv", "Perfect matchings as tail assignments", "boardMatchingEquiv",
                "For each z there is an equivalence between perfect matching subgraphs of boardGraph z and "
                + "TailAssignment z. The forward map takes the white partner of each black label, and the inverse "
                + "inserts the edges of the assignment.",
                DescribeRole.Definition)),
        []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        DescribeRole role, AssessedProvenance? provenance = null) =>
        Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), provenance ?? AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
