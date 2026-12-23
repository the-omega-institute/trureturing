using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.OneBendUniversal;

internal sealed class UniversalDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/OneBendUniversal/Universal.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RibbonEmbeddings/everett2010smalluniversal");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For every natural n a finite set P of exactly n plane points exists such that every simple graph on Fin n admitting a strict straight-line planar drawing has an injective vertex placement in P and a drawing by at most one bend per edge. The two closed segments of each actual edge meet exactly at their bend, an edge path contains no unrelated vertex, and two distinct edge paths intersect only at images of common endpoints. The componentwise marked layouts and the uniform finite rank-spacing argument establish all quantifiers together.",
        H("A common n-point set for every n-vertex planar graph"), Blocks(
            Describe.Lean(DescribeId.Create("statement-1"),
                DeclarationHandle.Create(Prefix + "marked_of_blocks"),
                H("Combining separate block layouts"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Suppose the vertices have finitely many block labels, each edge lies entirely in one block, and each block has a marked layout on its own vertices and edges. Choose a common width greater than every local rank and translate each block into an ordered disjoint interval. Edges in different blocks then satisfy the separation alternatives, and within-block inequalities are unchanged."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("statement-2"),
                DeclarationHandle.Create(Prefix + "marked_all_straight"),
                H("Marked layouts of all planar graphs"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Every finite simple graph that admits a strict straight-line planar drawing has a marked integer layout. Restrict the drawing to each connected component, choose its connected marked layout, and concatenate the components. This includes isolated vertices and the empty graph."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("statement-3"),
                DeclarationHandle.Create(Prefix + "exact_universal"),
                H("A common n-point set for every n-vertex planar graph"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every natural n a finite set P of exactly n plane points exists such that every simple graph on Fin n admitting a strict straight-line planar drawing has an injective vertex placement in P and a drawing by at most one bend per edge. The two closed segments of each actual edge meet exactly at their bend, an edge path contains no unrelated vertex, and two distinct edge paths intersect only at images of common endpoints. The componentwise marked layouts and the uniform finite rank-spacing argument establish all quantifiers together."))), DescribeRole.Theorem))));
}
