using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.Blattner;

internal sealed class BlattnerOrderedWordsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Ordered Words for dyadic signed-path continuants.",
        H("Ordered Words"),
        Blocks(
            Paragraph(Text("Finite Boolean functions encode signs in their original order. Fold and unfold operations preserve this indexing and give equivalences of the corresponding word types."))),
        []));
}
