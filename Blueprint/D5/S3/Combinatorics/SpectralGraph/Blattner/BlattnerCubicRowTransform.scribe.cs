using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.Blattner;

internal sealed class BlattnerCubicRowTransformDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cubic Row Transform for dyadic signed-path continuants.",
        H("Cubic Row Transform"),
        Blocks(
            Paragraph(Text("A row transform combines the periodic coordinate rows into identities that can be lifted across dyadic levels."))),
        []));
}
