using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.Blattner;

internal sealed class BlattnerModFourLabelsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Mod Four Labels for dyadic signed-path continuants.",
        H("Mod Four Labels"),
        Blocks(
            Paragraph(Text("Deletion expansions control the signed continuant modulo four. A continuant of degree at most three then lies in one of eight coefficient residue classes."))),
        []));
}
