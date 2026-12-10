using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees;

internal sealed class BroomInitialDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/BroomInitial";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        Header(Module,
            "Connected exact broom hosts of order seven contain an independent triple, and order-eight hosts admit a finite representative cover."),
        H("Small connected exact broom hosts"),
        Blocks(
            Node("broom-eight-cover", "Cover at order eight", "cover8", DescribeRole.Theorem,
                "Every connected graph on eight vertices satisfying RestrictedExact for the broom is isomorphic to a graph from the list of 83 masks. The list comes from the checked nonempty attachment blocks and is used in the order-nine cover."),
            Node("broom-independent-three", "An independent triple at order seven", "independent7", DescribeRole.Theorem,
                "Every connected graph on seven vertices satisfying RestrictedExact for the broom has three distinct pairwise nonadjacent vertices. The representative isomorphism transfers the triple from one of the 55 checked order-seven masks. The order-sixteen obstruction uses the triple in the broom component argument.")),
        []));

    private static DocumentBlock Node(string id, string title, string declaration,
        DescribeRole role, string prose, AssessedProvenance? provenance = null) => Describe.Lean(
        DescribeId.Create(id), DeclarationHandle.Create(Module + "." + declaration), H(title),
        StatementSource.WithoutFormula(), provenance ?? AssessedProvenance.FromRepo(),
        Blocks(Paragraph(Text(prose))), role);
}
