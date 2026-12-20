using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HoffmanLondon;

internal sealed class PathFourDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An independent set specifies exactly the vertices sent to the endpoints.",
        H("Homomorphisms into the four-vertex path"),
        Blocks(
            Describe.Lean(DescribeId.Create("path-four-orientations"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/HoffmanLondon/PathFour.homCount_pathFour"),
                H("Independent sets and orientations"), StatementSource.FromLean(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Fix a bipartition of the connected source. The image of a chosen vertex determines whether the map preserves or reverses the two classes. Within each class there is exactly one endpoint and one interior vertex."))),
                DescribeRole.Theorem)
        )));
}
