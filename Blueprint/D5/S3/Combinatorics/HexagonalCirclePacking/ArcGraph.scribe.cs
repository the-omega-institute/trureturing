using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.HexagonalCirclePacking;

internal sealed class ArcGraphDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/HexagonalCirclePacking/ArcGraph";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/barilramirez2026hexagonalpacking");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The real-plane graph joins the radius-two arc restrictions at their common endpoints and stays in the quarter plane for valid walks.",
        H("The continuous graph of the six translated arcs"),
        Blocks(
            Node("hex-packing-arcgraph-upperarc", "upperArc", "upperArc", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-arcgraph-cap", "cap", "cap", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-arcgraph-arcy", "arcY", "arcY", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-arcgraph-arcbegin", "arcBegin", "arcBegin", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-arcgraph-arcend", "arcEnd", "arcEnd", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-arcgraph-arcgraph", "arcGraph", "arcGraph", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-arcgraph-tracegraph", "traceGraph", "traceGraph", DescribeRole.Definition, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-arcgraph-cap-sq", "cap_sq", "cap sq", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-arcgraph-cap-pos", "cap_pos", "cap pos", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-arcgraph-arc-strict-range", "arc_strict_range", "arc strict range", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-arcgraph-arcgraph-oncircle", "arcGraph_onCircle", "arcGraph onCircle", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-arcgraph-edge-data", "edge_data", "edge data", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-arcgraph-tracegraph-cons", "traceGraph_cons", "traceGraph cons", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-arcgraph-real-circle-iff", "real_circle_iff", "real circle iff", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-arcgraph-locate-vert", "locate_vert", "locate vert", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-arcgraph-arcgraph-begin", "arcGraph_begin", "arcGraph begin", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-arcgraph-arcgraph-end", "arcGraph_end", "arcGraph end", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-arcgraph-tracegraph-continuous", "traceGraph_continuous", "traceGraph continuous", DescribeRole.Theorem, "The continuous height function is obtained by gluing the six translated types on their abscissa intervals."),
            Node("hex-packing-arcgraph-tracegraph-vertex", "traceGraph_vertex", "traceGraph vertex", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-arcgraph-arcgraph-nonowner-endpoint", "arcGraph_nonowner_endpoint", "arcGraph nonowner endpoint", DescribeRole.Theorem, "A different lattice disk can touch a restricted arc only at an endpoint."),
            Node("hex-packing-arcgraph-tracegraph-exterior", "traceGraph_exterior", "traceGraph exterior", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-arcgraph-arcgraph-nonnegative", "arcGraph_nonnegative", "arcGraph nonnegative", DescribeRole.Theorem, "This declaration is part of the checked canonical carrier and retains its exact Lean telescope."),
            Node("hex-packing-arcgraph-tracegraph-quarter-plane", "traceGraph_quarter_plane", "traceGraph quarter plane", DescribeRole.Theorem, "Every graph point has nonnegative coordinates when the trace starts at a valid port with nonnegative abscissa. This checks quarter-plane membership along entire arcs."),
            Node("hex-packing-arcgraph-tracegraph-nonowner-touch-vertex", "traceGraph_nonowner_touch_vertex", "traceGraph nonowner touch vertex", DescribeRole.Theorem, "If a lattice circle owns none of the trace arcs, any common boundary point is the real image of a trace vertex, including the final vertex."))));

    private static DocumentBlock Node(
        string id, string declaration, string title, DescribeRole role, string? narrative = null,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            narrative is null ? Blocks() : Blocks(Paragraph(Text(narrative))), role, resolution);
}
