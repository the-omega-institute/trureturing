using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.OneBendUniversal.External.TauCeti.Combinatorics.SimpleGraph;

internal sealed class DartDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/OneBendUniversal/External/TauCeti/Combinatorics/SimpleGraph/Dart.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RibbonEmbeddings/tauceti2026planarprerequisites");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The darts having a specified first vertex are equivalent to its neighbor set. Map a dart to its second vertex and reconstruct the unique dart from the corresponding neighbor.",
        H("Outgoing darts and neighbors"), Blocks(
            Describe.Lean(DescribeId.Create("statement-1"),
                DeclarationHandle.Create(Prefix + "dartFstEquivNeighborSet"),
                H("Outgoing darts and neighbors"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The darts having a specified first vertex are equivalent to its neighbor set. Map a dart to its second vertex and reconstruct the unique dart from the corresponding neighbor."))), DescribeRole.Definition))));
}
