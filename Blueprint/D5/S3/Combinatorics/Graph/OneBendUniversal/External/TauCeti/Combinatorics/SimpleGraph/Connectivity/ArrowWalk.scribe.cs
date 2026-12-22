using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.OneBendUniversal.External.TauCeti.Combinatorics.SimpleGraph.Connectivity;

internal sealed class ArrowWalkDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/OneBendUniversal/External/TauCeti/Combinatorics/SimpleGraph/Connectivity/ArrowWalk.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RibbonEmbeddings/tauceti2026planarprerequisites");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two vertices of an induced subgraph are reachable exactly when a walk between them in the original graph has its entire support within the vertex subset.",
        H("Reachability within an induced graph"), Blocks(
            Describe.Lean(DescribeId.Create("statement-1"),
                DeclarationHandle.Create(Prefix + "reachable_induce_iff"),
                H("Reachability within an induced graph"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Two vertices of an induced subgraph are reachable exactly when a walk between them in the original graph has its entire support within the vertex subset."))), DescribeRole.Theorem))));
}
