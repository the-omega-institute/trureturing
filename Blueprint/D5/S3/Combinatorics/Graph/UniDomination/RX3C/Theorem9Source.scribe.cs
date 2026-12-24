using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.UniDomination.RX3C;

internal sealed class Theorem9SourceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Order of the threshold-four graph.",
        H("Order of the threshold-four graph"),
        Blocks(Describe.Lean(
            DescribeId.Create("source-graph-order"),
            DeclarationHandle.Create("D5/S3/Combinatorics/Graph/UniDomination/RX3C/Theorem9Source.sourceGraph_order"),
            H("sourceGraph_order"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Computability/foucaudetal2026unidomination")),
            Blocks(Paragraph(Text("The clique comprises the ground elements and the independent vertices are grouped by triples. For a parameter p at least eight and a ground set of size three times p, the gadget sizes make the resulting graph order equal to p squared."))),
            DescribeRole.Theorem))));
}
