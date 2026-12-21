using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances.SixAdjacency;

internal sealed class BlockGraphDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Distances/SixAdjacency/BlockGraph.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Graphs from four-point blocks.",
        H("Graphs from four-point blocks"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("six-adjacency-block-graph"),
                DeclarationHandle.Create(Owner + "base"),
                H("The block graph"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Each copy consists of the nine points of a three-by-three grid. Two points of one copy are "
                    + "adjacent when both coordinates differ. Join different copies completely. Add a clique vertex "
                    + "for each selected block and make its old nonneighbors precisely the points of that block."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("six-adjacency-block-forces-distinguishers"),
                DeclarationHandle.Create(Owner + "apex_block_forces_all"),
                H("Apex and block vertex"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a block of size four, every six-adjacency generator of the join contains the new apex, "
                    + "the vertex of that block and all four points of the block. These are the six full "
                    + "distinguishers of the apex and the block vertex."))),
                DescribeRole.Theorem)),
        []));
}
