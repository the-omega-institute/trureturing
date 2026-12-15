using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.VertexConnectivity;

internal sealed class FragmentsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/VertexConnectivity/Fragments.";
    private static readonly LibraryNoteRef Paper =
        LibraryNoteRef.Create("D5/L/GraphInvariants/basicpotocnik2026twoedgeorbits");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Minimum vertex separators give fragments whose smallest members are permuted by graph automorphisms.",
        H("Fragments of minimum vertex separators"),
        Blocks(
            Paragraph(Text("The external boundary of a vertex set consists of its neighbors outside the set. "
                + "The opposite side omits the set and its boundary. A fragment has two nonempty sides "
                + "and an external boundary of minimum separator size. An atom minimizes the size of the "
                + "fragment itself. The boundary arguments follow Lemmas 12–14 and Corollary 15 of "
                + "Bašić and Potočnik, with the atom intersection result due to Watkins and Mader.")),
            Node("boundary-submodular", "Submodularity of the boundary", "boundary_submodular",
                "Closed neighborhoods preserve unions and send intersections into intersections. "
                + "Subtract the cardinalities of the sets to obtain the inequality.", true),
            Node("boundary-separates", "The boundary separates the two sides", "boundary_separates",
                "In the graph induced on the surviving vertices, the first side is closed under adjacency. "
                + "A walk from that side therefore cannot reach the opposite side.", false),
            Node("atom-exists", "An atom exists below the common degree",
                "exists_atom_of_vertexConnectivity_lt_degree",
                "The separator convention allows at most one surviving vertex. A deletion of that kind "
                + "uses at least the common degree in vertices. Below the degree, take the component "
                + "of one of two surviving unreachable vertices and minimize the size of a fragment.", false),
            Node("opposite-fragment", "The opposite side has the same boundary", "opposite_fragment",
                "The opposite side has no edges into the original side. Its boundary is contained "
                + "in the original boundary and minimality of the cut makes the two boundaries equal.", true),
            Node("atom-contained-in-fragment", "An atom meeting a fragment is contained in it",
                "subset_of_inter_nonempty",
                "Submodularity bounds the boundary of the intersection. If the union had an empty "
                + "opposite side, the size of the opposite fragment would instead force the union "
                + "boundary to be too large. The intersection is a fragment and minimality forces containment.",
                true),
            Node("atoms-disjoint", "Intersecting atoms coincide", "eq_of_inter_nonempty",
                "Containment and equality of atom sizes give equality.", true),
            Node("atom-in-boundary", "An atom meeting a boundary lies in it", "subset_boundary_of_mem",
                "An atom meeting either side of a fragment would be contained in that side, "
                + "away from the boundary.", true),
            Node("atom-map", "Automorphisms preserve atoms", "map",
                "A graph automorphism carries external boundaries and opposite sides to their images. "
                + "The inverse preserves the size comparison with all fragments.", true))));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        bool sourceLemma) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.FromLean(),
            sourceLemma ? AssessedProvenance.FromLiterature(Paper) : AssessedProvenance.FromRepo(Paper),
            Blocks(Paragraph(Text(prose))), DescribeRole.Lemma);
}
