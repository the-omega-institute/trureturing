using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.StarDecompositions;
internal sealed class HighDegreeDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/StarDecompositions/HighDegree.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "High minimum degree.", H("High minimum degree"), Blocks(
            Describe.Lean(DescribeId.Create("star-high-degree-1"),
                DeclarationHandle.Create(Prefix + "starDecomposition_of_highMinDegree"),
                H("Decomposition by rounding half degrees"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For k at least five, minimum degree at least 2k and adjacent degree-sum at least k squared suffice in a complete multipartite graph. Residues of the half-degrees are rounded to allowed scores while preserving the total. The cut bound controls the rounding deficit on every vertex subset, so the prescribed scores are realized by an orientation."))),
                DescribeRole.Theorem))));
}
