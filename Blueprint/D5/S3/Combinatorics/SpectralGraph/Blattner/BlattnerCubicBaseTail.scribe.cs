using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.Blattner;

internal sealed class BlattnerCubicBaseTailDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cubic Base Tail for dyadic signed-path continuants.",
        H("Cubic Base Tail"),
        Blocks(
            Paragraph(Text("Normalized tails and block recurrences complete the transfer across the dyadic split."))),
        []));
}
