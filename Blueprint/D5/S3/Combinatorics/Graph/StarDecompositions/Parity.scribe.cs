using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.StarDecompositions;
internal sealed class ParityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/StarDecompositions/Parity.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Outdegree parity.", H("Outdegree parity"), Blocks(
            Describe.Lean(DescribeId.Create("star-parity-1"),
                DeclarationHandle.Create(Prefix + "exists_orientation_avoiding_positive_score"),
                H("Avoiding a forbidden positive score"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In a complete multipartite graph on at least four vertices, every positive score can be avoided by all outdegrees simultaneously. The proof uses orientations with prescribed parities, obtained by reversing paths in connected components. Fixing an incident edge subset controls the outdegree of a chosen vertex while meeting the parity conditions elsewhere."))),
                DescribeRole.Theorem))));
}
