using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.Blattner;

internal sealed class BlattnerContinuantsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Continuants for dyadic signed-path continuants.",
        H("Continuants"),
        Blocks(
            Paragraph(Text("The interval recurrence gives splitting, reversal and fold identities for weighted paths. Coefficient bounds follow from path length."))),
        []));
}
