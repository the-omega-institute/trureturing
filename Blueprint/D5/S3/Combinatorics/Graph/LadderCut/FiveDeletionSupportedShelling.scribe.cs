using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.LadderCut;

internal sealed class FiveDeletionSupportedShellingDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/LadderCut/FiveDeletionSupportedShelling.";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/TriangleFreeGraphs/agarwalbasakdubeyghosh2026laddercuts");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "If the family of supported four-sets in a maximum-label block of the five-deletion ladder complex is nonempty and admits a finite tree of good vertex splits, then its complex has a pure shelling of rank four.",
        H("Shelling supported four-sets by vertex splits"),
        Blocks(
            Node("five-deletion-good-vertex-splits", "GoodVertexSplits",
                "Good vertex splits", DescribeRole.Definition,
                "A leaf has at most one facet. At a split at v, every facet A containing v has a facet B in the same family that avoids v and contains A ∖ {v}. Both subfamilies must in turn admit good vertex splits, retaining each facet in full."),
            Node("five-deletion-supported-four-sets", "supportedFourSets",
                "Supported four-sets", DescribeRole.Definition,
                "Label each physical vertex by twice its column plus its row, with rows 0 and 1. Fix a ladder with at least two columns, either physical seam, and a vertex m. A supported set A has four vertices with labels strictly below the label of m. Deleting A together with m disconnects the literal ladder graph, and deleting A together with some vertex y outside A with label strictly below the label of m also disconnects the graph."),
            Node("five-deletion-supported-four-set-complex", "supportedFourSetComplex",
                "Complex of supported four-sets", DescribeRole.Definition,
                "Its faces are the nonempty subsets of the supported four-sets for the given seam and maximum label."),
            Node("five-deletion-supported-four-set-maximal-faces", "supportedFourSetComplex_maximal_iff",
                "Maximal faces of the supported complex", DescribeRole.Theorem,
                "A face is maximal exactly when it is one of the supported four-sets. Each face lies in a supported four-set, and any inclusion between two supported four-sets is an equality since both have four vertices."),
            Node("five-deletion-supported-four-set-shellability", "supportedFourSetComplex_shellable",
                "A good split tree gives a pure shelling of rank four", DescribeRole.Theorem,
                "Assume the supported family is nonempty and has a finite tree of good vertex splits. At each split list the avoiding branch first. The child enumerations handle pairs within a branch. For an earlier avoiding facet E and a later containing facet A, the splitter v lies in A ∖ E. The given cofacet B precedes A in the avoiding branch and satisfies A ∖ B = {v}. The resulting order enumerates every maximal face exactly once, and all have four vertices."))));

    private static DocumentBlock Node(string id, string declaration, string title, DescribeRole role, string text) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(text))), role);
}
