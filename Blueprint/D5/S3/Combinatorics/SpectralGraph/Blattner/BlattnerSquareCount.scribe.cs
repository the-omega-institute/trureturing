using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.Blattner;

internal sealed class BlattnerSquareCountDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Spectral bounds force the cancellation needed for the quadratic count.",
        H("Square Count"),
        Blocks(
            Paragraph(Text("Root sums and the refined bounds force the diagonal weights to vanish where required. The ordered-word fold count then gives the unconditional total."))),
        []));
}
