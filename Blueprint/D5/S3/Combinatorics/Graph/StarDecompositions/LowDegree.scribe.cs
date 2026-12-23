using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.StarDecompositions;
internal sealed class LowDegreeDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/StarDecompositions/LowDegree.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Low-degree vertices.", H("Low-degree vertices"), Blocks(
            Describe.Lean(DescribeId.Create("star-low-degree-1"),
                DeclarationHandle.Create(Prefix + "starDecomposition_of_lowDegree_cyclic"),
                H("Decomposition around a low-degree vertex"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For k at least nine, an adjacent degree-sum of at least k squared suffices for a complete multipartite graph with a vertex with degree between k+1 and 2k-1 inclusive. Orient the induced graph outside the pivot part subject to its edge-density bound. Use cyclic allocation on edges across the part to complete the scores."))),
                DescribeRole.Theorem))));
}
