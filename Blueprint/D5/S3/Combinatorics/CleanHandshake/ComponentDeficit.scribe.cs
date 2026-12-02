using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.CleanHandshake;

internal sealed class CleanHandshakeComponentDeficitDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/CleanHandshake/ComponentDeficit.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A deficit in the number of listed edges forces unmarked vertices in two components.",
        H("Component counts for a finite family of edges"),
        Blocks(
            Describe.Lean(DescribeId.Create("endpoint-graph"), DeclarationHandle.Create(Owner + "endpointGraph"),
                H("Endpoint graph"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A finite family lists pairs of vertices. Its underlying simple graph joins distinct vertices that occur together in either order. Each listed pair, including loops and repeated pairs, counts once in its component."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("unmarked-vertices"), DeclarationHandle.Create(Owner + "exists_unmarked_of_card_add_two_lt"),
                H("Two components with unmarked vertices"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Fix a distinguished vertex and two ways to mark one endpoint of each listed edge. If the family size plus two is less than the number of vertices, two distinct components away from the distinguished vertex each have one more vertex than listed edge. In the first component some vertex misses the first marking. In the second some vertex misses the second marking."))),
                DescribeRole.Theorem)),
        []));
}
