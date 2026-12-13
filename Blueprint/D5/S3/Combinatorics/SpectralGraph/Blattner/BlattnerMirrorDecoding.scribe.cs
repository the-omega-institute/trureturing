using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.Blattner;

internal sealed class BlattnerMirrorDecodingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Mirror Decoding for dyadic signed-path continuants.",
        H("Mirror Decoding"),
        Blocks(
            Paragraph(Text("Modular coefficient differences recover the comparison of signs on reflected edges, with indices measured from the two ends of the same interval."))),
        []));
}
