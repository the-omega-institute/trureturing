using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees;

internal sealed class BroomNineDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/BroomNine";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        Header(Module,
            "The order-nine connected exact broom hosts admit a finite representative cover."),
        H("Connected exact broom hosts of order nine"),
        Blocks(
            Node("broom-nine-cover", "Cover at order nine", "cover9", DescribeRole.Theorem,
                "Every connected graph on nine vertices satisfying RestrictedExact for the broom is isomorphic to a graph from the list of 29 masks. Checked relabelings and strict comparisons classify the 21,165 nonempty attachments from the order-eight list. The order-eleven refutation uses this cover to start its last two steps.")),
        []));

    private static DocumentBlock Node(string id, string title, string declaration,
        DescribeRole role, string prose, AssessedProvenance? provenance = null) => Describe.Lean(
        DescribeId.Create(id), DeclarationHandle.Create(Module + "." + declaration), H(title),
        StatementSource.WithoutFormula(), provenance ?? AssessedProvenance.FromRepo(),
        Blocks(Paragraph(Text(prose))), role);
}
