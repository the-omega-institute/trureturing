using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.OneBendUniversal;

internal sealed class ConnectedDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/OneBendUniversal/Connected.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RibbonEmbeddings/everett2010smalluniversal");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every connected simple graph on Fin n that admits a strict straight-line planar drawing has a marked integer layout. Orders below three are treated directly. For larger orders the Euclidean drawing defines an angular rotation with signed Euler characteristic two, a maximal planar-map supergraph is two-connected, and its near-triangulation gives the layout.",
        H("From straight-line planarity to a marked layout"), Blocks(
            Describe.Lean(DescribeId.Create("statement-1"),
                DeclarationHandle.Create(Prefix + "marked_of_planarMap"),
                H("Marked layouts of two-connected maps"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A two-vertex-connected planar map of order at least three may be completed to a near-triangulation preserving the marked outer edge. The enumerated simple boundary and canonical ordering provide a marked layout, which restricts to the original graph."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("statement-2"),
                DeclarationHandle.Create(Prefix + "maximal_planarMap_two_connected"),
                H("Maximal connected planar maps are two-connected"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("If a connected finite simple graph on at least three vertices admits a planar map and is maximal among planar-map supergraphs on those vertices, then deleting any one vertex leaves it connected. A cut vertex would have consecutive rotation neighbors in different components, allowing a new chord along the common face and contradicting maximality."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("statement-3"),
                DeclarationHandle.Create(Prefix + "marked_connected_straight"),
                H("From straight-line planarity to a marked layout"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Every connected simple graph on Fin n that admits a strict straight-line planar drawing has a marked integer layout. Orders below three are treated directly. For larger orders the Euclidean drawing defines an angular rotation with signed Euler characteristic two, a maximal planar-map supergraph is two-connected, and its near-triangulation gives the layout."))), DescribeRole.Theorem))));
}
