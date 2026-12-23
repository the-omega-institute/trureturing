using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.HexagonalCirclePacking;

internal sealed class ArcWalkDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/HexagonalCirclePacking/ArcWalk";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/barilramirez2026hexagonalpacking");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Walks begin at translated tangencies of radius-two disks. Every letter specifies one of the six left-to-right circular arcs.",
        H("Six oriented arcs of the hexagonal packing"),
        Blocks(
            Node("hex-packing-arcwalk-arc", "Arc", "Arc", DescribeRole.Definition, "The six types U, F, D, barred U, barred F and barred D specify the owning semicircle and translated endpoints."),
            Node("hex-packing-arcwalk-port", "Port", "Port", DescribeRole.Definition, "The X port is a horizontal tangency. L and R are the two odd-height congruence classes of diagonal tangencies."),
            Node("hex-packing-arcwalk-vertex", "Vertex", "Vertex", DescribeRole.Definition, "A vertex records an integer abscissa, a nonnegative height in units of √3 and its tangency port."),
            Node("hex-packing-arcwalk-arcedge", "ArcEdge", "ArcEdge", DescribeRole.Definition, "All six edges increase abscissa. Each diagonal increases it by one and each horizontal arc by two."),
            Node("hex-packing-arcwalk-arctrace", "ArcTrace", "ArcTrace", DescribeRole.Definition, "The trace records each starting vertex and the final endpoint separately."),
            Node("hex-packing-arcwalk-arctrace-append", "append", "append", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-arcwalk-origin", "origin", "origin", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-arcwalk-arcvalid", "ArcValid", "ArcValid", DescribeRole.Definition, "Nonempty words start at the fixed horizontal tangency and finish on the horizontal axis."),
            Node("hex-packing-arcwalk-arc-source", "source", "source", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-arcwalk-arc-target", "target", "target", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-arcwalk-arctrace-trace-unique", "trace_unique", "trace unique", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-arcwalk-arcedge-increases-x", "increases_x", "increases x", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-arcwalk-arctrace-x-le", "x_le", "x le", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-arcwalk-arctrace-x-lt", "x_lt", "x lt", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-arcwalk-packingpoint", "PackingPoint", "PackingPoint", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-arcwalk-vertex-point", "point", "point", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-arcwalk-papercenter", "PaperCenter", "PaperCenter", DescribeRole.Definition, "The centre IDs have the form (2 + 4m + 2k, 2k) with integer indices m and k."),
            Node("hex-packing-arcwalk-papercenter-iff", "paperCenter_iff", "paperCenter iff", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-arcwalk-paperstartoffset", "paperStartOffset", "paperStartOffset", DescribeRole.Definition, "In the order U, F, D, barred U, barred F and barred D the start offsets are (−2,0), (−1,1), (1,1), (1,−1), (−1,−1) and (−2,0)."),
            Node("hex-packing-arcwalk-paperfinishoffset", "paperFinishOffset", "paperFinishOffset", DescribeRole.Definition, "In the same order the finish offsets are (−1,1), (1,1), (2,0), (2,0), (1,−1) and (−1,−1). The southeast arcs descend as drawn on page 2 and used by the matching returns in equations (7) and (8), despite the prose saying every diagonal increases height."),
            Node("hex-packing-arcwalk-offsetpoint", "offsetPoint", "offsetPoint", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-arcwalk-paperarcendpoints", "PaperArcEndpoints", "PaperArcEndpoints", DescribeRole.Definition, "Both endpoints use offsets of the same radius-two disk and one oriented arc."),
            Node("hex-packing-arcwalk-paperport-criterion", "PaperPort", "PaperPort", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-arcwalk-arcedge-paperport", "paperPort", "paperPort", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-arcwalk-arcedge-iff-paperarcendpoints", "arcEdge_iff_paperArcEndpoints", "arcEdge iff paperArcEndpoints", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-arcwalk-arctrace-vertex-paperport", "vertex_paperPort", "vertex paperPort", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-arcwalk-paperoncircle", "paperOnCircle", "paperOnCircle", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-arcwalk-papervertexcircles", "paperVertexCircles", "paperVertexCircles", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-arcwalk-papervertexcircles-exact", "paperVertexCircles_exact", "paperVertexCircles exact", DescribeRole.Theorem, "Exactly two disks pass through each reachable vertex, including a disk that owns neither incident arc."),
            Node("hex-packing-arcwalk-paperarcowner", "paperArcOwner", "paperArcOwner", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-arcwalk-paperendpointwalk", "PaperEndpointWalk", "PaperEndpointWalk", DescribeRole.Definition, "Concatenate exactly the translated arc types with nonnegative endpoint heights. The real-plane graph is subsequently proved to stay in the quarter plane."),
            Node("hex-packing-arcwalk-paperendpointwalk-iff-arctrace", "paperEndpointWalk_iff_arcTrace", "paperEndpointWalk iff arcTrace", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-arcwalk-arcvalid-iff-paperendpointwalk", "arcValid_iff_paperEndpointWalk", "arcValid iff paperEndpointWalk", DescribeRole.Theorem, "The port-labelled walk and the translated endpoint walk give the same independent arc-word carrier."),
            Node("hex-packing-arcwalk-trace-first-vertex", "trace_first_vertex", "trace first vertex", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-arcwalk-origin-paperport", "origin_paperPort", "origin paperPort", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."))));

    private static DocumentBlock Node(
        string id, string declaration, string title, DescribeRole role, string? narrative = null,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            narrative is null ? Blocks() : Blocks(Paragraph(Text(narrative))), role, resolution);
}
