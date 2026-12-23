using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances.SixAdjacency;

internal sealed class BaseGeneratorDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Distances/SixAdjacency/BaseGenerator.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Six-adjacency generation by the old vertices.",
        H("Six-adjacency generation by the old vertices"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("six-adjacency-old-generator"),
                DeclarationHandle.Create(Owner + "old_vertices_generator"),
                H("The old points generate the base graph"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Suppose each block has four points, meets each copy at most once and shares at most one point "
                    + "with any other block. The old points form a six-adjacency generator. Pairs within one copy "
                    + "already have six local distinguishers. The old nonneighbors of a grid point form its row "
                    + "and column, counted with their common point only once. For other pairs, the symmetric "
                    + "difference of their old nonneighbor sets gives at least six distinguishers."))),
                DescribeRole.Theorem)),
        []));
}
