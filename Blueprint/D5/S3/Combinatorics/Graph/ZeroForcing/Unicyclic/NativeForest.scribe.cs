using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.ZeroForcing.Unicyclic;

internal sealed class NativeForestDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Deleting the edges of the unique cycle roots each remaining tree at its cycle vertex.",
        H("The forest attached to the cycle"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("native-unique-cycle"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/ZeroForcing/Unicyclic/NativeForest.UniqueCycle"),
                H("Uniqueness of the undirected cycle"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Certificates/mukherjeeray2026connected")),
                Blocks(
                    Paragraph(Text("A closed walk c in G represents the unique undirected cycle when c is a simple cycle and every simple cycle, based at any vertex, has the same undirected edge set as c. The start and direction are free.")),
                    Paragraph(Text("Delete the edges of c from the original graph. The remaining graph is a forest. Connectedness ensures that each vertex reaches a cycle vertex in its residual component. Each edge off the cycle is a bridge, so a tree component cannot join two different cycle vertices. Distances to the cycle roots orient the remaining edges from parents to children."))),
                DescribeRole.Definition))));
}
