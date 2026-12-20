using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HoffmanLondon;

internal sealed class SevenVerticesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The root image determines the starting point of each arm.",
        H("Rooted homomorphisms on seven vertices"),
        Blocks(
            Describe.Lean(DescribeId.Create("hoffman-london-attached-leaf-is-tree"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/HoffmanLondon/SevenVertices.attachedLeaf_isTree"),
                H("The attached-leaf tree"), StatementSource.FromLean(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The central vertex reaches every vertex and the six edges meet the connected tree criterion."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("arm-extension"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/HoffmanLondon/SevenVertices.arm_succ"),
                H("Extending an arm"), StatementSource.FromLean(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The first edge chooses a neighbor. The remaining chain starts at that neighbor."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hoffman-london-path-seven-count"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/HoffmanLondon/SevenVertices.path_seven_count"),
                H("The seven-vertex path"), StatementSource.FromLean(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The root lies at an endpoint and the sole arm has six edges."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hoffman-london-attached-leaf-count"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/HoffmanLondon/SevenVertices.attached_leaf_count"),
                H("The attached-leaf count"), StatementSource.FromLean(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The root is the third vertex of the six-vertex path. Its three arms have lengths two, three and one."))),
                DescribeRole.Theorem)
        )));
}
