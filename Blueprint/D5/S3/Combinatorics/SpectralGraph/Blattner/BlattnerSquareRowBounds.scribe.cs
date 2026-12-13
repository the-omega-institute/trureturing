using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.Blattner;

internal sealed class BlattnerSquareRowBoundsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Square Row Bounds for dyadic signed-path continuants.",
        H("Square Row Bounds"),
        Blocks(
            Paragraph(Text("Reflected diagonal defects and paired edge products give sharpened eigenvalue bounds in the degree-two case."))),
        []));
}
