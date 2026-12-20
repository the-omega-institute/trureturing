using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.Blattner;

internal sealed class BlattnerSpectralDecimationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Spectral Decimation for dyadic signed-path continuants.",
        H("Spectral Decimation"),
        Blocks(
            Paragraph(Text("Decimating the weighted path gives a matrix whose reversed characteristic polynomial is the matching polynomial. Bounds on matrix rows control the roots."))),
        []));
}
