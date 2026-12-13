using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.Blattner;

internal sealed class BlattnerCubicColumnPairingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cubic Column Pairing for dyadic signed-path continuants.",
        H("Cubic Column Pairing"),
        Blocks(
            Paragraph(Text("Pairing coefficient columns reduces the obstruction to a smaller collection of rows and preserves its constant term."))),
        []));
}
