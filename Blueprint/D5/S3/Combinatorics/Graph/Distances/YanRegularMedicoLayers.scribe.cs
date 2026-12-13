using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances;

internal sealed class YanRegularMedicoLayersDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rooted wedge counting and the first two layers of a regular graph with a medico vertex.",
        H("Rooted layer counts"),
        Blocks(Paragraph(Text(
            "The proof of Problem 5.1 uses the finite count of oriented wedges to complete "
            + "upward squares. The predecessor bounds give the base case for the induction "
            + "on labels by subsets of the root neighborhood.")))),
        []));
}
